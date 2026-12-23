"""Print a verdict as "accepted NUM/DEN", "rejected" or "checker-failed"."""

import json
import sys

try:
    v = json.loads(sys.argv[1])
except (ValueError, IndexError):
    print("checker-failed")
    sys.exit()
print(f"accepted {v['num']}/{v['den']}" if v["accepted"] else "rejected")
