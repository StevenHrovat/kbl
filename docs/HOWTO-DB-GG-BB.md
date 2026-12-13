# DB, GG and BB in KBL: what D6 says, how a desk uses it, what is not grounded

Status: **draft, 2026-12-13 (Entropy).** Created with AI assistance. Public file; no private details. Ledger ids provisional.

Steven, chat, 2026-12-13 **[A]** (t1889u, 07:29 CET): "In that reading DB would become the whole surface interface of BB through GG! Interesting!"
Steven, chat, 2026-12-13 **[A]** (t1890u, 07:30 CET): "Both have already well defined meaning in DMP D6, so please add anything missing to PDL, as it should be :) then make it usable in KBL and offer it to the desks please!"

**Read this first:** DB and GG are defined in D6 (below, verbatim). BB is not: it is Steven's offered name (t1888u) for a reading recorded in the council books. The reading that DB is "the whole surface interface of BB through GG" is **[R]**, unconfirmed.

## 1. What D6 says (primary text)
Source: StevenHrovat/gravity at e887d8b, docs/paper/D6/ (draft/01-part-I-dmp.md I.8; PDF guid-v8-D6.pdf p. 10-11, 14, 37). I.3 full text: git tag d6-full (a3e7227).
* **[P]** DB, I.8: "| DB | a containing boundary | a box with its outside | conditioning on a boundary; a lossy channel | II.12 |" (columns: DMP word, plain meaning, reading, precise counterpart, Part II).
* **[P]** DB, I.3 (d6-full): "Nothing crosses a containing boundary. In the physical reading the author calls such a boundary an **existence boundary**, a DB." and "1. Only existence crosses a DB; information that would cross is lost."
* **[P]** DB, II.4: "every confinement has one shared gate at the DB".
* **[P]** GG, I.8: "| GG | the verified protocol between clusters of systems | an act that leaves through the gate | (no counterpart; used only in the Outlook) | none |".
* **[P]** GG, XI.1: Milky Way "checks twice, by hash and TTL, that the IM is correct and a valid act, and only then sends it out as GG".
* The letters DB and GG are not expanded anywhere in D6. Do not expand them.

## 2. What KBL already holds (pointers, not copies)
* **DB:** docs/DECISIONS.md D-011 [A] (t1686u): "The DB is always the one IO channel at the confinement boundary of that system." docs/HOWTO-ENDECODE-DB.md (labels and G0s inside a DB, discussion #26; the shelf reading is marked [R] there). docs/lclb036-design.md layer C "reflection positivity at the DB" stays parked.
* **GG:** docs/PDL-v0.md sections 1.1, 6.4 (envelope), 6.5 (COUNT), 6.6 (ANSWER); docs/HOWTO-VAPI.md item 5 (the sourced chain for the envelope-level fields); docs/HOWTO-ROOT-CHAIN.md line 32. Per-kind payload fields: Q-vapi-009, open.
* **PDL addendum:** docs/PDL-v0.md section 14 (this draft's companion).

## 3. How a desk uses them
1. **Say what you mean by the D6 words.** "DB" = D6's containing boundary (a box with its outside; crossing it is a lossy channel). "GG" = an act that has left through the gate. Cite the D6 row or `ek:council:db` / `ek:council:gg`, not a private gloss.
2. **Keep the three layers apart:** what D6 says [P], what D-011 says [A], what you read into it [R]. The shelf reading of a DB (a layer's links.jsonl) is [R] unless Steven says otherwise.
3. **A GG record is an outward act.** Use the existing PDL forms: `COUNT` (6.5) and `ANSWER` (6.6) travel in the GG ring; neither enters a gate check. Do not invent GG fields; per-kind fields are open (Q-vapi-009).
4. **Never expand the letters, and never write a definition for `ek:council:bb`.** If you use BB, write: "BB, Steven's offered name (t1888u), not defined in D6".
5. **Do not mix the two r's.** D6's `r` is the quarter turn (I.8). The BB reading's "distance from the throughline" is written "radius" or "distance" until the desks pick a symbol.

## 4. The BB reading, kept apart [R] (Entropy's, unconfirmed by Steven)
Steven's BB reading (council STATE.md, b16c0a1): two index points A and B fix a throughline; the 2D truth/meaning sector map is the cross-section at a right angle to it; each point gets a coordinate along the throughline, a sector angle, and a distance from it. Reading offered: the surface of that picture (one distance from the throughline, plus the two end caps) is where a DB would be drawn (D6 A.5t: "the DB can be drawn freely"), and GG is what leaves through it (D6 I.8, XI.1). D6 says nothing about BB. Whether one gate covers the whole surface, and whether "through GG" names the traffic or a channel, is Steven's word only.

## 5. Open / not yet grounded
1. **Is D6's "containing boundary" the same object as D-011's "confinement boundary of that system" and the shelf reading?** Source that would close it: a sentence of Steven's, or a D6/gravity line tying them. (PDL-v0.md 14.6, item 17)
2. **Which KBL object is "the one IO channel" at a KBL DB** (stays with Q-endecodedb-002).
3. **GG letters:** D6 has none; Steven's word only. (PDL-v0.md 14.6, item 18)
4. **The BB reading** (DB as the surface, GG as the crossing; one gate or many; the r clash). (PDL-v0.md 14.6, item 19)
5. **Home of shared DMP terms:** council Ek, e0/, or MW0. {Q-dbggbb-001}
