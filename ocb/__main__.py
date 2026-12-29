"""python3 -m ocb seed|queries. Created with AI assistance."""
import os
import sys

from ocb import run_queries
from ocb.seed import main as seed_main, DEFAULT_DB


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print("usage: python3 -m ocb seed [--dumps DIR] [--db PATH] [--timelines PATH] [--layer EK]\n"
              "       python3 -m ocb queries [--db PATH]")
        return 0
    cmd, rest = argv[0], argv[1:]
    if cmd == "seed":
        return seed_main(rest)
    if cmd == "queries":
        db = DEFAULT_DB
        if len(rest) == 2 and rest[0] == "--db":
            db = rest[1]
        elif rest:
            print("usage: python3 -m ocb queries [--db PATH]")
            return 2
        if not os.path.exists(db):
            print("OCB store not found: %s; run python3 -m ocb seed first" % db)
            return 1
        run_queries.run(db)
        return 0
    print("unknown command: %s" % cmd)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
