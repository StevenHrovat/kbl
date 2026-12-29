#!/usr/bin/env python3
"""Run ocb/queries.sql against the OCB store, read-only, and print every result set."""
import os
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SQL = os.path.join(HERE, "queries.sql")


def split_statements(text):
    stmts, buf = [], []
    for line in text.splitlines():
        buf.append(line)
        if sqlite3.complete_statement("\n".join(buf)):
            s = "\n".join(buf).strip()
            if any(l.strip() and not l.strip().startswith("--") for l in s.splitlines()):
                stmts.append(s)
            buf = []
    return stmts


def _read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def run(db, sql=SQL, out=sys.stdout):
    con = sqlite3.connect("file:%s?mode=ro" % db, uri=True)
    try:
        for stmt in split_statements(_read(sql)):
            comments = [l.strip()[2:].strip() for l in stmt.splitlines() if l.strip().startswith("--")]
            print("\n" + "\n".join("-- " + c for c in comments), file=out)
            cur = con.execute(stmt)
            cols = [d[0] for d in cur.description]
            rows = cur.fetchall()
            print(" | ".join(cols), file=out)
            for r in rows:
                print(" | ".join("NULL" if v is None else str(v) for v in r), file=out)
            print("(%d row%s)" % (len(rows), "" if len(rows) == 1 else "s"), file=out)
    finally:
        con.close()
