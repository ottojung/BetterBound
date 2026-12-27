"""Reading the records, from a folder or from a commit.

A copy of the data branch can be a plain folder, or a git repository that knows the names of all
files and has the contents of some. `records` takes either. From a repository it reads the
commit that is checked out, not the files on the disk, and fetches the contents it needs in a
few large requests: with fifty thousand submissions, all files together are close to a gigabyte.
"""

import os
import subprocess

AT_ONCE = 20000  # contents in one request


class Folder:
    def __init__(self, root):
        self.root = root
        self.names = {os.path.relpath(os.path.join(at, f), root) for at, _, files in os.walk(root) for f in files}

    def many(self, names):
        """The contents of the files, one after another, in the order of the names."""
        for name in names:
            with open(os.path.join(self.root, name), "rb") as f:
                yield f.read()


class Commit:
    def __init__(self, root):
        self.root, self.ids = root, {}
        for line in self.git("ls-tree", "-r", "-z", "HEAD").split(b"\0")[:-1]:
            about, name = line.split(b"\t", 1)
            self.ids[name.decode()] = about.split()[2]
        self.names = self.ids.keys()

    def git(self, *args, given=None):
        return subprocess.run(["git", "-C", self.root, *args], input=given, check=True, stdout=subprocess.PIPE).stdout

    def fetch(self, ids):
        """Get what is missing of the contents. Git would get each one in a request of its own."""
        here = subprocess.run(["git", "-C", self.root, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)"],
                              check=True, capture_output=True).stdout.split()
        missing = sorted(set(ids).difference(here))
        for i in range(0, len(missing), AT_ONCE):
            self.git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                     "--filter=blob:none", "--stdin", "origin", given=b"\n".join(missing[i:i + AT_ONCE]) + b"\n")

    def many(self, names):
        ids = [self.ids[name] for name in names]
        if not ids:
            return
        self.fetch(ids)
        cat = subprocess.Popen(["git", "-C", self.root, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        # What cat-file says is as long as it likes, so it is asked for a little at a time.
        for i in range(0, len(ids), 200):
            cat.stdin.write(b"\n".join(ids[i:i + 200]) + b"\n")
            cat.stdin.flush()
            for _ in ids[i:i + 200]:
                yield cat.stdout.read(int(cat.stdout.readline().split()[2]))
                cat.stdout.read(1)
        cat.stdin.close()
        cat.wait()


def records(root):
    return Commit(root) if os.path.exists(os.path.join(root, ".git")) else Folder(root)
