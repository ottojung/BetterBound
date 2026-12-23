"""Small helpers for calling the GitHub REST API from workflow steps."""

import json
import os
import urllib.request

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")


def call(method, path, body=None, token=None):
    """Call the REST API and return the decoded JSON answer (or None)."""
    token = token or os.environ.get("GITHUB_TOKEN")
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(API + path, data=data, method=method)
    req.add_header("Accept", "application/vnd.github+json")
    req.add_header("X-GitHub-Api-Version", "2022-11-28")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    if data is not None:
        req.add_header("Content-Type", "application/json")
    with urllib.request.urlopen(req, timeout=60) as resp:
        raw = resp.read()
    return json.loads(raw) if raw else None


def raw_file(repo, path, ref, token=None):
    """The bytes of one file at one commit."""
    token = token or os.environ.get("GITHUB_TOKEN")
    req = urllib.request.Request(f"{API}/repos/{repo}/contents/{path}?ref={ref}")
    req.add_header("Accept", "application/vnd.github.raw")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read()


def set_output(name, value):
    """Set a step output."""
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
        f.write(f"{name}={value}\n")
