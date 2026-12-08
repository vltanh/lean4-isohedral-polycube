#!/usr/bin/env python3
"""Copy the independent statement's definitions from the Lean library."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFINITIONS = ROOT / "IsohedralPolycube/Defs.lean"
CHALLENGE = ROOT / "Palomar/Challenge.lean"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def block_bounds(source):
    if source.count(BEGIN) != 1 or source.count(END) != 1:
        raise SystemExit("Expected one shared definitions block")
    start = source.index(BEGIN)
    end = source.index(END, start) + len(END)
    return start, end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    definitions = DEFINITIONS.read_text()
    challenge = CHALLENGE.read_text()
    first, last = block_bounds(definitions)
    start, end = block_bounds(challenge)
    shared = definitions[first:last]
    if args.check:
        if challenge[start:end] != shared:
            raise SystemExit("Run python3 scripts/sync_challenge_defs.py to update the Challenge")
    else:
        CHALLENGE.write_text(challenge[:start] + shared + challenge[end:])


if __name__ == "__main__":
    main()
