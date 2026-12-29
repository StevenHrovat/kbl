# PDL parser stress-test report

Tested 2026-12-29 (Europe/Berlin) on /workspace/kbl-main, branch main, commit 72d7e23. Testing only: no parser or repository changes, no commit, no push, no mint, no og command. Repository working tree at the end: clean.

**Verdict: not yet up to snuff as the strict, conforming parser and gate for the PDL v0.4.1 truth core.** It is usable now as a reader and lossless serializer for the existing files, or as a non-blocking sidecar. It already appears as adopted in pdl/README.md, P-009 and D-013. I recommend fixing or explicitly resolving the core gaps below before confirming that adoption.

## 1. Baseline

<code>python3 -m unittest pdl.tests.test_pdl_v1</code>: **35 run, 35 passed, 0 failed, 0 errors**, exit 0.

| Tracked file | validate | roundtrip | Independent byte comparison |
|---|---|---|---|
| <code>e0/pin.pdl</code> | exit 0; 1 finding(s), 0 error(s) | exit 0; byte-identical | identical (979 bytes) |
| <code>e0/verbs.pdl</code> | exit 0; 1 finding(s), 0 error(s) | exit 0; byte-identical | identical (434 bytes) |
| <code>layers/council/ek.pdl</code> | exit 0; 3 finding(s), 0 error(s); OPEN def-open ×1, OPEN ek-hash-open ×1 | exit 0; byte-identical | identical (1350 bytes) |
| <code>layers/pnp/ek.pdl</code> | exit 0; 2 finding(s), 0 error(s); OPEN ek-hash-open ×1 | exit 0; byte-identical | identical (2414 bytes) |
| <code>layers/pnp/o1-lclb036.pdl</code> | exit 0; 5 finding(s), 0 error(s); INFO span-unchecked ×4 | exit 0; byte-identical | identical (4402 bytes) |
| <code>layers/rd/ek.pdl</code> | exit 0; 5 finding(s), 0 error(s); OPEN def-open ×3, OPEN ek-hash-open ×1 | exit 0; byte-identical | identical (828 bytes) |
| <code>layers/ref/cmos-reference-reading.pdl</code> | exit 0; 1 finding(s), 0 error(s) | exit 0; byte-identical | identical (4572 bytes) |

All 7 tracked files validate with 0 errors and round-trip byte-identically. The open findings and unchecked spans are consistent with the documented behavior. The tracked Ek files still use placeholder hashes (<code>&lt;not-computed&gt;</code>), which differs from the EBNF but is a documented compatibility extension.

Lossless round trips are a relatively weak test: the selective serializer retains the original source text for unchanged nodes. A byte-identical round trip therefore does not by itself prove that the parser interpreted every field correctly.

## 2. Method

Read docs/PDL-v0.md section 4 (including the section 4.4 gates), pdl/README.md, and the relevant related sections. Each constructed case was run through the actual CLI commands <code>parse</code>, <code>validate</code> and <code>roundtrip</code>, and its serialized bytes were compared in Python.

The CLI discovers repository libraries only when the input file is inside a checkout, and it has no option to point an outside file at the library checkout. To keep scratch inputs out of the repository while preserving the same validation context, inputs were placed in <code>parser-test/mirror/</code>, which contains copies of the E0 verbs and pin, the three layer Ek files, the spec marker and the G0 record. The unmodified code in /workspace/kbl-main was executed.

Most cases use this common base, followed by the test statement:

```pdl
E0 PIN oewn-2025 SHA256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe ;
ENTITY e0:glass = SENSE oewn-14905454-n AS "glass" ;
ENTITY e0:brittleness = SENSE oewn-04946724-n AS "brittleness" ;
VERB v:equal = SENSE oewn-02670846-v ARGS (statement, statement) ;
EK tst OVER E0 @oewn-2025 HASH abababababababababababababababababababababababababababababababab {
  TERM ek:tst:alpha = "alpha term" DEF PMID 1 ;
  TERM ek:tst:beta = "beta term" DEF NOT_WRITTEN ;
} ;
LAYER tst OVER E0 @oewn-2025 EK tst @abababababababababababababababababababababababababababababababab ;
```

The witnesses in these tests are synthetic syntax fixtures, not evidence for any claim.

## 3. Grammar coverage

**82/86 constructed grammar cases passed** (parsed, validated with exit 0, and round-tripped byte-identically). All 13 top-level statement forms in section 4.3 have at least one passing case: ENTITY, VERB, E0 PIN, EK, LINK, compact, PIQ, READING, SEARCHED, LAYER, SAY, COUNT and ANSWER.

The four failing cases reduce to two gaps:

1. **String sources on witnesses are rejected** (3 cases). Section 4.3 defines <code>source</code> as PMID, PMC, COMMIT, HAND_IN, or a string, and <code>witness</code> permits <code>[ source [ span ] ]</code>. <code>WITNESS [P] source_quote "named source" "quote"</code> and the same form with a span fail. Quoted string sources do work in EK term definitions and PIQ sources. <code>WITNESS [A] author_words COMMIT abc123 notes.md "author words"</code> works, so the [A] tag itself is supported.
2. **Unquoted SAY text is rejected** (1 case). Section 4.3 writes <code>say = "SAY" who [ "ON" ref { "," ref } ] "[" tag "]" free_text</code>, but <code>free_text</code> is not defined. Quoted SAY works and is the form illustrated in section 6.3. This is an ambiguity in the spec more than a clear defect.

| # | Construct | Accepted | Byte-identical round trip | Notes |
|---:|---|---|---|---|
| 000 | ENTITY minimal | yes | yes |  |
| 001 | ENTITY with AS | yes | yes |  |
| 002 | ENTITY all synset parts of speech | yes | yes |  |
| 003 | VERB minimal | yes | yes |  |
| 004 | VERB with INVERSE | yes | yes |  |
| 005 | E0 PIN | yes | yes | The common base contains the E0 PIN. |
| 006 | EK minimal one TERM | yes | yes |  |
| 007 | EK multiple terms, OVERRIDES, XID | yes | yes |  |
| 008 | EK DEF all source forms | yes | yes |  |
| 009 | LINK phase positive +0.9 | yes | yes |  |
| 010 | LINK phase negative -0.9 | yes | yes |  |
| 011 | LINK phase positive upper bound +1 | yes | yes |  |
| 012 | LINK phase negative upper bound -1.0 | yes | yes |  |
| 013 | LINK phase small positive +0.0001 | yes | yes |  |
| 014 | LINK phase undecided ? | yes | yes |  |
| 015 | LINK with Ek endpoints | yes | yes |  |
| 016 | LINK id separated by attached colon | yes | yes |  |
| 017 | LINK dotted id body | yes | yes |  |
| 018 | LINK CONTEXT single kv | yes | yes |  |
| 019 | LINK CONTEXT list kv | yes | yes |  |
| 020 | LINK SCOPE | yes | yes |  |
| 021 | LINK multiple witnesses, all four tags | yes | yes |  |
| 022 | LINK witness [A] signed | no | n/a | <code>022-grammar-LINK-witness-A-signed.pdl:10:96: expected a LINK clause or ';'</code> |
| 023 | LINK witness [A] with COMMIT | yes | yes |  |
| 024 | WITNESS tag [A] on undecided link | yes | yes |  |
| 025 | WITNESS tag [P] on undecided link | yes | yes |  |
| 026 | WITNESS tag [R] on undecided link | yes | yes |  |
| 027 | WITNESS tag [AI] on undecided link | yes | yes |  |
| 028 | WITNESS all named kinds | yes | yes |  |
| 029 | WITNESS source PMID | yes | yes |  |
| 030 | WITNESS source PMC | yes | yes |  |
| 031 | WITNESS source COMMIT | yes | yes |  |
| 032 | WITNESS source COMMIT path | yes | yes |  |
| 033 | WITNESS source HAND_IN | yes | yes |  |
| 034 | WITNESS source string | no | n/a | <code>034-grammar-WITNESS-source-string.pdl:10:96: expected a LINK clause or ';'</code> |
| 035 | WITNESS string source with span | no | n/a | <code>035-grammar-WITNESS-string-source-with-span.pdl:10:96: expected a LINK clause or ';'</code> |
| 036 | WITNESS span .. with PMID | yes | yes |  |
| 037 | WITNESS span .. with PMC | yes | yes |  |
| 038 | WITNESS span .. with COMMIT | yes | yes |  |
| 039 | WITNESS span .. with COMMIT path | yes | yes |  |
| 040 | WITNESS span .. with HAND_IN | yes | yes |  |
| 041 | ECHO independent_of list with note | yes | yes |  |
| 042 | ECHO reflection_of EXTRA_R 0 | yes | yes |  |
| 043 | ECHO unchecked | yes | yes |  |
| 044 | ECHO unchecked with note | yes | yes |  |
| 045 | GIVEN open PIQ | yes | yes | Reports held-at-question. |
| 046 | GIVEN collapsed positive PIQ | yes | yes | Reports given-released. |
| 047 | BEARS_ON single | yes | yes |  |
| 048 | BEARS_ON list | yes | yes |  |
| 049 | SESSION | yes | yes |  |
| 050 | LINK all optional clauses in grammar order | yes | yes | Reports held-at-question. |
| 051 | compact + without verb, explicit ids | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 052 | compact - without verb, explicit ids | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 053 | compact ? without verb, explicit ids | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 054 | compact + with verb | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 055 | compact - with verb | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 056 | compact documented surface form | yes | yes | Syntax accepted; the compact statement itself is not checked for witnesses or declarations (see section 4). |
| 057 | PIQ minimal viable | yes | yes |  |
| 058 | PIQ unclear | yes | yes |  |
| 059 | PIQ all optional clauses | yes | yes |  |
| 060 | PIQ string SOURCE | yes | yes |  |
| 061 | READING tag [A] | yes | yes |  |
| 062 | READING tag [P] | yes | yes |  |
| 063 | READING tag [R] | yes | yes |  |
| 064 | READING tag [AI] | yes | yes |  |
| 065 | READING AT token | yes | yes |  |
| 066 | READING TEXT_NOT_IN_REPO | yes | yes |  |
| 067 | ANSWER minimal | yes | yes |  |
| 068 | ANSWER all optional clauses | yes | yes |  |
| 069 | ANSWER EMBEDDING DEF_OPEN | yes | yes |  |
| 070 | SEARCHED minimal | yes | yes |  |
| 071 | SEARCHED with SESSION | yes | yes |  |
| 072 | LAYER minimal | yes | yes |  |
| 073 | LAYER EK and USES single | yes | yes |  |
| 074 | LAYER USES list | yes | yes |  |
| 075 | SAY minimal quoted | yes | yes |  |
| 076 | SAY ON list | yes | yes |  |
| 077 | SAY unquoted free_text | no | n/a | <code>077-grammar-SAY-unquoted-free-text.pdl:10:16: expected a string</code> |
| 078 | SAY and COUNT tag [A] | yes | yes |  |
| 079 | SAY and COUNT tag [P] | yes | yes |  |
| 080 | SAY and COUNT tag [R] | yes | yes |  |
| 081 | SAY and COUNT tag [AI] | yes | yes |  |
| 082 | COUNT single kv | yes | yes |  |
| 083 | COUNT list kv | yes | yes |  |
| 084 | Unicode and escaped strings | yes | yes |  |
| 085 | CRLF, tabs, comments, no final newline | yes | yes |  |

The grammar leaves <code>token</code>, <code>number</code>, <code>int</code>, <code>hex</code>, <code>kv</code>, <code>xid</code>, <code>who</code>, <code>path</code>, <code>lname</code> and <code>free_text</code> without lexical definitions. Tests for those elements used conventional ASCII forms, plus the <code>key: value</code> form shown in the spec's COUNT example.

Outside section 4.3, the proposed GG envelope in section 6.4 is not implemented in its documented brace form; P-009 says the parser accepts only a flat v1 extension. NOTEBOOK and PAGE are also documented as unimplemented. The parser additionally accepts v1 extensions (GG, SUPERSEDE, RETRACT) and compatibility forms.

## 4. Rejection battery (form only)

**This battery tests form only.** It does not test whether any claim is true.

- Inputs: **130**. Cleanly rejected with a diagnostic: **91**. Rejected only by an unhandled exception: **1**. Accepted with exit 0: **38**.
- Error classes: **15**. Fully caught: **6**. Partially caught: **8**. No clean catch: **1**.
- Two rejections were incidental and did not detect the intended problem: the duplicate PIQ case failed because the second PIQ collapsed to a missing LINK, and the empty-string [A] source failed because witness string sources are unsupported generally. The span-without-source case parsed and was rejected only because its [P] source_quote had no source.
- The ordinary malformed cases mostly gave clear, located errors. Tokenizer errors report the location as <code>&lt;string&gt;</code> instead of the filename, but still give line and column.

| Error class | Caught cleanly | Crash | Accepted | Representative message |
|---|---:|---:|---:|---|
| Bad tags | 9/9 | 0 | 0 | <code>087-negative-witness-tag-X.pdl:10:95: unknown tag [X]</code> |
| Phase out of range | 6/6 | 0 | 0 | <code>ERROR   magnitude-bounds [tst:l1] @581..685: tst:l1 magnitude 1.1 is outside [0, 1] / ERROR   magnitude-bounds @595..599: magnitude 1.1 is outside [0, 1]</code> |
| Malformed phase | 9/9 | 0 | 0 | <code>102-negative-phase-0-5.pdl:10:15: expected a signed phase (+m, -m, or ?)</code> |
| Malformed spans | 6/8 | 0 | 2 | <code>111-negative-span-missing-end.pdl:10:115: expected a name, got '"quote"'</code> |
| Wrong separators | 10/11 | 0 | 1 | <code>119-negative-missing-comma-in-triple.pdl:10:30: expected ,, got 'v'</code> |
| Undeclared verbs | 1/1 | 0 | 0 | <code>ERROR   verb-undeclared [tst:l1] @581..691: tst:l1 uses v:nonexistent, which is not a declared VERB</code> |
| Undeclared terms | 2/5 | 0 | 3 | <code>ERROR   ek-unresolved [tst:l1] @581..695: tst:l1 endpoint ek:tst:nonexistent is not in the layer Ek</code> |
| Truncated statements | 8/8 | 0 | 0 | <code>136-negative-missing-final-semicolon.pdl:11:1: expected ;, got ''</code> |
| Bad Unicode | 11/14 | 0 | 3 | <code>144-negative-invalid-UTF-8-byte.pdl: not utf-8: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte</code> |
| Duplicate ids | 1/8 | 0 | 7 | <code>ERROR   collapse-target [PIQ:q] @673..820: PIQ:q COLLAPSED TO tst:l1, which is not a LINK here</code> |
| Malformed identifiers | 5/11 | 0 | 6 | <code>166-negative-LINK-without-namespaced-id.pdl:10:13: expected a name, got '+'</code> |
| Malformed sources and hashes | 1/9 | 0 | 8 | <code>181-negative-empty-string-source-for-A.pdl:10:84: expected a LINK clause or ';'</code> |
| Witness and sign gates | 9/9 | 0 | 0 | <code>ERROR   signed-needs-witness [tst:l1] @581..639: tst:l1 is signed and has no [P] or [A] witness; [R] and [AI] alone can only make '?'</code> |
| PIQ, answer and other gates | 13/18 | 1 | 4 | <code>ERROR   echo-extra-r [tst:l2] @686..827: tst:l2 ECHO reflection_of requires EXTRA_R 0</code> |
| Clause order and repetition | 0/4 | 0 | 4 | <code>No diagnostic for this case.</code> |

### Accepted cases, grouped by importance

**Core gaps that affect the truth core:**

- **Undeclared E0 terms and malformed endpoints.** Every identifier starting with <code>e0:</code> is treated as resolved. Section 4.4 check 1 requires every entity to resolve to a sense in pinned E0 or a term in the layer's pinned Ek. P-009 documents that OEWN is not vendored, but the CLI gives no warning. An ANSWER over two never-declared E0 terms was accepted with <code>EMBEDDING RESOLVED</code>. Bare endpoints and endpoints in the wrong namespace also passed validation with no diagnostic.
- **Layer scope.** A link in layer <code>tst</code> used <code>ek:pnp:sat</code> without declaring <code>USES pnp</code>. Section 3.6 says another layer's Ek is visible only through <code>USES</code>. An EK block for layer <code>one</code> could also declare a term named <code>ek:other:a</code>.
- **Duplicate identifiers.** Seven of eight duplicate cases passed silently, including two LINKs with the same id and opposite signs. The eighth failed for an unrelated reason. In a further test, two conflicting LINKs shared one id, a PIQ collapsed to that id, and a dependent link was released as positive, with 0 errors. Reference lookup returns the first definition found. Section 3.3 says a verb is declared once; the EBNF itself does not state a general uniqueness rule.
- **Pins and source formats.** A non-hex E0 pin and two conflicting E0 pins passed. Non-integer PMID/PMC and non-hex COMMIT/HAND_IN values were accepted as sources for signed links. A LAYER could name an EK hash different from the EK block's hash. A non-hex EK hash is accepted with an open finding; placeholder hashes are an intentional extension while item 13e is open, but arbitrary non-hex values get the same treatment. The validator does not compute or verify EK hashes.
- **Compact statements bypass the gate (additional test, not included in the counts above).** <code>+0.9 ek:tst:missing v:never_verb e0:missing ;</code> passed <code>validate</code> with exit 0 and no diagnostic about the statement: no witness, an undeclared verb and an undeclared Ek term. A full LINK with the same content would fail. Section 4.3 says compact forms expand to LINKs and need witnesses before passing the gate. Requesting expansion through the Python pipeline did serialize this as a LINK, but still produced no error. Out-of-range compact magnitudes are rejected.
- **ANSWER with a nonexistent reading.** When the PIQ itself had no FROM READING, an ANSWER naming a nonexistent reading passed.

**Literal grammar deviations, lower severity:** reordered LINK and PIQ clauses, repeated SCOPE (the last value replaced the first in the IR), empty CONTEXT and COUNT lists, and SAY or COUNT without the required tag. These are outside the written EBNF.

**Reversed spans and underspecified characters:** reversed spans such as <code>@9..2</code> were accepted. The EBNF does not explicitly require ascending bounds, although a reversed range cannot describe a normal span. NUL characters inside strings, Arabic-Indic digits in a magnitude, and a mixed Latin/Cyrillic E0 identifier were also accepted; the spec does not define the allowed characters for these productions. The mixed-script identifier is also an undeclared E0 term.

**Omitted spans are legal.** In section 4.3 a witness span is optional, so a sourced quote without a span correctly passed. Incomplete or non-numeric spans were rejected.

### Full rejection table

| # | Error class | Test | Result | Message |
|---:|---|---|---|---|
| 087 | Bad tags | witness tag [X] | rejected | <code>087-negative-witness-tag-X.pdl:10:95: unknown tag [X]</code> |
| 088 | Bad tags | witness tag [S] | rejected | <code>088-negative-witness-tag-S.pdl:10:95: unknown tag [S]</code> |
| 089 | Bad tags | witness tag [p] | rejected | <code>089-negative-witness-tag-p.pdl:10:95: unknown tag [p]</code> |
| 090 | Bad tags | witness tag [ai] | rejected | <code>090-negative-witness-tag-ai.pdl:10:95: unknown tag [ai]</code> |
| 091 | Bad tags | witness tag [] | rejected | <code>091-negative-witness-tag.pdl:10:95: expected a name, got ']'</code> |
| 092 | Bad tags | reading tag [X] | rejected | <code>092-negative-reading-tag-X.pdl:10:20: unknown tag [X]</code> |
| 093 | Bad tags | SAY tag [X] | rejected | <code>093-negative-SAY-tag-X.pdl:10:13: unknown tag [X]</code> |
| 094 | Bad tags | COUNT tag [X] | rejected | <code>094-negative-COUNT-tag-X.pdl:11:18: unknown tag [X]</code> |
| 095 | Bad tags | unclosed tag bracket | rejected | <code>095-negative-unclosed-tag-bracket.pdl:10:67: expected ], got 'source_quote'</code> |
| 096 | Phase out of range | phase +1.1 | rejected | <code>ERROR   magnitude-bounds [tst:l1] @581..685: tst:l1 magnitude 1.1 is outside [0, 1] / ERROR   magnitude-bounds @595..599: magnitude 1.1 is outside [0, 1]</code> |
| 097 | Phase out of range | phase -1.1 | rejected | <code>ERROR   magnitude-bounds [tst:l1] @581..685: tst:l1 magnitude 1.1 is outside [0, 1] / ERROR   magnitude-bounds @595..599: magnitude 1.1 is outside [0, 1]</code> |
| 098 | Phase out of range | phase +2 | rejected | <code>ERROR   magnitude-bounds [tst:l1] @581..683: tst:l1 magnitude 2 is outside [0, 1] / ERROR   magnitude-bounds @595..597: magnitude 2 is outside [0, 1]</code> |
| 099 | Phase out of range | phase -100 | rejected | <code>ERROR   magnitude-bounds [tst:l1] @581..685: tst:l1 magnitude 100 is outside [0, 1] / ERROR   magnitude-bounds @595..599: magnitude 100 is outside [0, 1]</code> |
| 100 | Phase out of range | phase +1.001 | rejected | <code>ERROR   magnitude-bounds [tst:l1] @581..687: tst:l1 magnitude 1.001 is outside [0, 1] / ERROR   magnitude-bounds @595..601: magnitude 1.001 is outside [0, 1]</code> |
| 101 | Phase out of range | compact phase +1.1 | rejected | <code>ERROR   magnitude-bounds @581..585: magnitude 1.1 is outside [0, 1]</code> |
| 102 | Malformed phase | phase 0.5 | rejected | <code>102-negative-phase-0-5.pdl:10:15: expected a signed phase (+m, -m, or ?)</code> |
| 103 | Malformed phase | phase + | rejected | <code>103-negative-phase.pdl:10:17: expected a magnitude in [0, 1]</code> |
| 104 | Malformed phase | phase ++0.5 | rejected | <code>104-negative-phase-0-5.pdl:10:16: expected a magnitude in [0, 1]</code> |
| 105 | Malformed phase | phase ?0.5 | rejected | <code>105-negative-phase-0-5.pdl:10:16: expected (, got '0.5'</code> |
| 106 | Malformed phase | phase turn | rejected | <code>106-negative-phase-turn.pdl:10:15: expected a signed phase (+m, -m, or ?)</code> |
| 107 | Malformed phase | phase pi | rejected | <code>107-negative-phase-pi.pdl:10:15: expected a signed phase (+m, -m, or ?)</code> |
| 108 | Malformed phase | phase +NaN | rejected | <code>108-negative-phase-NaN.pdl:10:16: expected a magnitude in [0, 1]</code> |
| 109 | Malformed phase | phase +1e0 | rejected | <code>109-negative-phase-1e0.pdl:10:16: expected a magnitude in [0, 1]</code> |
| 110 | Malformed phase | phase +1.2.3 | rejected | <code>110-negative-phase-1-2-3.pdl:10:16: expected a magnitude in [0, 1]</code> |
| 111 | Malformed spans | span missing end | rejected | <code>111-negative-span-missing-end.pdl:10:115: expected a name, got '"quote"'</code> |
| 112 | Malformed spans | span missing start | rejected | <code>112-negative-span-missing-start.pdl:10:111: expected a name, got '..'</code> |
| 113 | Malformed spans | span nonnumeric | rejected | <code>113-negative-span-nonnumeric.pdl:10:111: span bounds must be integers</code> |
| 114 | Malformed spans | span fractional | rejected | <code>114-negative-span-fractional.pdl:10:111: span bounds must be integers</code> |
| 115 | Malformed spans | reversed span | **ACCEPTED** | <code>INFO    span-unchecked [tst:l1] @581..706: tst:l1 span @9..2 was not byte-checked</code> |
| 116 | Malformed spans | span wrong separator | rejected | <code>116-negative-span-wrong-separator.pdl:10:115: expected .., got '"quote"'</code> |
| 117 | Malformed spans | PMID reversed span | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 118 | Malformed spans | span without source | rejected | <code>ERROR   p-source-required [tst:l1] @581..677: tst:l1 [P] source_quote has no source</code> (incidental rejection; see above) |
| 119 | Wrong separators | missing comma in triple | rejected | <code>119-negative-missing-comma-in-triple.pdl:10:30: expected ,, got 'v'</code> |
| 120 | Wrong separators | semicolon inside triple | rejected | <code>120-negative-semicolon-inside-triple.pdl:10:29: expected ,, got ';'</code> |
| 121 | Wrong separators | trailing comma in triple | rejected | <code>121-negative-trailing-comma-in-triple.pdl:10:54: expected ), got ','</code> |
| 122 | Wrong separators | missing colon after link id | rejected | <code>122-negative-missing-colon-after-link-id.pdl:10:13: expected :, got '+'</code> |
| 123 | Wrong separators | statement ends with period | rejected | <code>123-negative-statement-ends-with-period.pdl:10:104: expected a LINK clause or ';'</code> |
| 124 | Wrong separators | square brackets around triple | rejected | <code>124-negative-square-brackets-around-triple.pdl:10:20: expected (, got '['</code> |
| 125 | Wrong separators | BEARS_ON missing comma | rejected | <code>125-negative-BEARS-ON-missing-comma.pdl:12:119: expected a LINK clause or ';'</code> |
| 126 | Wrong separators | BEARS_ON trailing comma | rejected | <code>126-negative-BEARS-ON-trailing-comma.pdl:11:119: expected a name, got ';'</code> |
| 127 | Wrong separators | VERB args wrong separator | rejected | <code>127-negative-VERB-args-wrong-separator.pdl:10:49: expected ,, got 'process'</code> |
| 128 | Wrong separators | CONTEXT empty is required nonempty | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 129 | Wrong separators | LAYER USES trailing comma | rejected | <code>129-negative-LAYER-USES-trailing-comma.pdl:10:42: expected a name, got ';'</code> |
| 130 | Undeclared verbs | undeclared verb | rejected | <code>ERROR   verb-undeclared [tst:l1] @581..691: tst:l1 uses v:nonexistent, which is not a declared VERB</code> |
| 131 | Undeclared terms | undeclared Ek subject | rejected | <code>ERROR   ek-unresolved [tst:l1] @581..695: tst:l1 endpoint ek:tst:nonexistent is not in the layer Ek</code> |
| 132 | Undeclared terms | undeclared Ek object | rejected | <code>ERROR   ek-unresolved [tst:l1] @581..692: tst:l1 endpoint ek:nonexistentlayer:x is not in the layer Ek</code> |
| 133 | Undeclared terms | undeclared E0 subject | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 134 | Undeclared terms | both endpoints undeclared E0 | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 135 | Undeclared terms | Ek from another layer without USES | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 136 | Truncated statements | missing final semicolon | rejected | <code>136-negative-missing-final-semicolon.pdl:11:1: expected ;, got ''</code> |
| 137 | Truncated statements | truncated inside triple | rejected | <code>137-negative-truncated-inside-triple.pdl:11:1: expected a name, got ''</code> |
| 138 | Truncated statements | unterminated string | rejected | <code>&lt;string&gt;:10:30: unterminated string</code> |
| 139 | Truncated statements | unterminated string ending in backslash | rejected | <code>&lt;string&gt;:10:30: unterminated string</code> |
| 140 | Truncated statements | unterminated EK | rejected | <code>140-negative-unterminated-EK.pdl:11:1: expected }, got ''</code> |
| 141 | Truncated statements | empty EK | rejected | <code>141-negative-empty-EK.pdl:10:99: an EK block needs at least one TERM</code> |
| 142 | Truncated statements | LINK keyword only | rejected | <code>142-negative-LINK-keyword-only.pdl:11:1: expected a name, got ''</code> |
| 143 | Truncated statements | trailing garbage | rejected | <code>143-negative-trailing-garbage.pdl:11:1: expected a statement, got ')'</code> |
| 144 | Bad Unicode | invalid UTF-8 byte | rejected | <code>144-negative-invalid-UTF-8-byte.pdl: not utf-8: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte</code> |
| 145 | Bad Unicode | truncated UTF-8 sequence | rejected | <code>145-negative-truncated-UTF-8-sequence.pdl: not utf-8: 'utf-8' codec can't decode bytes in position 676-677: invalid continuation byte</code> |
| 146 | Bad Unicode | UTF-8 encoded surrogate | rejected | <code>146-negative-UTF-8-encoded-surrogate.pdl: not utf-8: 'utf-8' codec can't decode byte 0xed in position 30: invalid continuation byte</code> |
| 147 | Bad Unicode | leading BOM | rejected | <code>&lt;string&gt;:1:1: PDL source must not start with a BOM</code> |
| 148 | Bad Unicode | NUL inside identifier | rejected | <code>&lt;string&gt;:10:11: unexpected character '\x00'</code> |
| 149 | Bad Unicode | NUL inside string | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 150 | Bad Unicode | zero-width space inside keyword | rejected | <code>&lt;string&gt;:10:3: unexpected character '\u200b'</code> |
| 151 | Bad Unicode | Cyrillic homoglyph in keyword | rejected | <code>151-negative-Cyrillic-homoglyph-in-keyword.pdl:10:1: expected a statement, got 'LІNK'</code> |
| 152 | Bad Unicode | Cyrillic homoglyph in tag | rejected | <code>152-negative-Cyrillic-homoglyph-in-tag.pdl:10:65: unknown tag [Р]</code> |
| 153 | Bad Unicode | fullwidth delimiters | rejected | <code>&lt;string&gt;:10:20: unexpected character '（'</code> |
| 154 | Bad Unicode | emoji outside string | rejected | <code>&lt;string&gt;:11:1: unexpected character '🧪'</code> |
| 155 | Bad Unicode | Unicode superscript magnitude | rejected | <code>155-negative-Unicode-superscript-magnitude.pdl:10:16: expected a magnitude in [0, 1]</code> |
| 156 | Bad Unicode | Arabic-Indic digits in phase | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 157 | Bad Unicode | mixed Unicode and ASCII in E0 id | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 158 | Duplicate ids | duplicate LINK identical | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 159 | Duplicate ids | duplicate LINK conflicting signs | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 160 | Duplicate ids | duplicate READING | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 161 | Duplicate ids | LINK and READING share id | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 162 | Duplicate ids | duplicate PIQ | rejected | <code>ERROR   collapse-target [PIQ:q] @673..820: PIQ:q COLLAPSED TO tst:l1, which is not a LINK here</code> (incidental rejection; see above) |
| 163 | Duplicate ids | duplicate conflicting VERB | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 164 | Duplicate ids | duplicate conflicting ENTITY | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 165 | Duplicate ids | duplicate Ek TERM | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 166 | Malformed identifiers | LINK without namespaced id | rejected | <code>166-negative-LINK-without-namespaced-id.pdl:10:13: expected a name, got '+'</code> |
| 167 | Malformed identifiers | LINK id missing body | rejected | <code>167-negative-LINK-id-missing-body.pdl:10:11: expected a name, got ':'</code> |
| 168 | Malformed identifiers | LINK extra colon in id | rejected | <code>168-negative-LINK-extra-colon-in-id.pdl:10:12: expected a signed phase (+m, -m, or ?)</code> |
| 169 | Malformed identifiers | subject has wrong namespace | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 170 | Malformed identifiers | bare endpoint | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 171 | Malformed identifiers | declared verb used? object uses verb namespace | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 172 | Malformed identifiers | empty E0 id | rejected | <code>172-negative-empty-E0-id.pdl:10:24: expected a name, got ','</code> |
| 173 | Malformed identifiers | EK term belongs to different layer | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 174 | Malformed identifiers | invalid ENTITY synset | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 175 | Malformed identifiers | invalid VERB synset | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 176 | Malformed identifiers | PIQ wrong namespace | rejected | <code>176-negative-PIQ-wrong-namespace.pdl:10:1: PIQ id must be PIQ:&lt;name&gt;</code> |
| 177 | Malformed sources and hashes | noninteger PMID | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 178 | Malformed sources and hashes | noninteger PMC | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 179 | Malformed sources and hashes | nonhex COMMIT | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 180 | Malformed sources and hashes | nonhex HAND_IN | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 181 | Malformed sources and hashes | empty string source for A | rejected | <code>181-negative-empty-string-source-for-A.pdl:10:84: expected a LINK clause or ';'</code> (incidental rejection; see above) |
| 182 | Malformed sources and hashes | nonhex EK hash | **ACCEPTED** | <code>OPEN    ek-hash-open [one] @581..657: EK one HASH nothex: no hash until PDL open item 13e (hash granularity) is decided</code> |
| 183 | Malformed sources and hashes | mismatched LAYER EK hash | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 184 | Malformed sources and hashes | nonhex E0 pin | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 185 | Malformed sources and hashes | conflicting E0 pin | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 186 | Witness and sign gates | signed link without witness | rejected | <code>ERROR   signed-needs-witness [tst:l1] @581..639: tst:l1 is signed and has no [P] or [A] witness; [R] and [AI] alone can only make '?'</code> |
| 187 | Witness and sign gates | signed link with only R | rejected | <code>ERROR   signed-needs-witness [tst:l1] @581..665: tst:l1 is signed and has no [P] or [A] witness; [R] and [AI] alone can only make '?'</code> |
| 188 | Witness and sign gates | signed link with only AI | rejected | <code>ERROR   signed-needs-witness [tst:l1] @581..671: tst:l1 is signed and has no [P] or [A] witness; [R] and [AI] alone can only make '?'</code> |
| 189 | Witness and sign gates | P source_quote without source | rejected | <code>ERROR   p-source-required [tst:l1] @581..670: tst:l1 [P] source_quote has no source</code> |
| 190 | Witness and sign gates | A witness without source | rejected | <code>ERROR   a-witness-source [tst:l1] @581..670: tst:l1 [A] witness needs a source and verbatim text</code> |
| 191 | Witness and sign gates | A witness empty text | rejected | <code>ERROR   a-witness-source [tst:l1] @581..675: tst:l1 [A] witness needs a source and verbatim text</code> |
| 192 | Witness and sign gates | unquoted TEXT_NOT_IN_REPO witness | rejected | <code>192-negative-unquoted-TEXT-NOT-IN-REPO-witness.pdl:10:90: expected a string</code> |
| 193 | Witness and sign gates | quoted TEXT_NOT_IN_REPO witness | rejected | <code>ERROR   text-not-in-repo-witness [tst:l1] @581..691: TEXT_NOT_IN_REPO is never a witness</code> |
| 194 | Witness and sign gates | negative link with SEARCHED alone | rejected | <code>ERROR   signed-needs-witness [tst:l1] @655..713: tst:l1 is signed and has no [P] or [A] witness; [R] and [AI] alone can only make '?' / ERROR   searched-not-falsity [tst:l1] @655..713: tst:l1 is '-' and rests on SEARCHED alone; a zero hit count is scoped absence, not falsity</code> |
| 195 | PIQ, answer and other gates | reflection with nonzero EXTRA_R | rejected | <code>ERROR   echo-extra-r [tst:l2] @686..827: tst:l2 ECHO reflection_of requires EXTRA_R 0</code> |
| 196 | PIQ, answer and other gates | nonnumeric EXTRA_R | **CRASH** | <code>ValueError: invalid literal for int() with base 10: 'abc'</code> |
| 197 | PIQ, answer and other gates | GIVEN missing PIQ | rejected | <code>ERROR   given-missing [tst:l1] @581..702: tst:l1 is GIVEN PIQ:missing, which is not a PIQ in this document</code> |
| 198 | PIQ, answer and other gates | PIQ missing FIXED | rejected | <code>198-negative-PIQ-missing-FIXED.pdl:10:40: PIQ is missing FIXED</code> |
| 199 | PIQ, answer and other gates | PIQ invalid SEEMS | rejected | <code>199-negative-PIQ-invalid-SEEMS.pdl:10:66: SEEMS must be viable or unclear</code> |
| 200 | PIQ, answer and other gates | PIQ collapses to missing link | rejected | <code>ERROR   collapse-target [PIQ:q] @581..728: PIQ:q COLLAPSED TO tst:l1, which is not a LINK here</code> |
| 201 | PIQ, answer and other gates | PIQ collapses to undecided link | rejected | <code>ERROR   collapse-target [PIQ:q] @726..873: PIQ:q COLLAPSED TO tst:l1, which is not a signed LINK</code> |
| 202 | PIQ, answer and other gates | PIQ double collapse | rejected | <code>202-negative-PIQ-double-collapse.pdl:12:127: expected a PIQ clause or ';'</code> |
| 203 | PIQ, answer and other gates | ANSWER missing PIQ | rejected | <code>ERROR   answer-mismatch [gg:a1] @686..741: gg:a1 OF PIQ:q does not name a PIQ</code> |
| 204 | PIQ, answer and other gates | ANSWER mismatched reading | rejected | <code>ERROR   answer-mismatch [gg:a1] @877..935: gg:a1 FROM READING does not match its PIQ</code> |
| 205 | PIQ, answer and other gates | ANSWER mismatched link | rejected | <code>ERROR   answer-mismatch [gg:a1] @982..1037: gg:a1 LINK tst:l2 does not match PIQ:q COLLAPSED TO tst:l1</code> |
| 206 | PIQ, answer and other gates | ANSWER wrong embedding | rejected | <code>ERROR   embedding-stamp [gg:a1] @877..951: gg:a1 says EMBEDDING DEF_OPEN; the gate stamps RESOLVED</code> |
| 207 | PIQ, answer and other gates | ANSWER on PIQ without reading, nonexistent reading | **ACCEPTED** | <code>INFO    gg-inert [gg:a1] @798..862: ANSWER is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness / INFO    embedding-unstamped [gg:a1] @798..862: gg:a1 EMBEDDING is unstamped; the gate would write RESOLVED</code> |
| 208 | PIQ, answer and other gates | SEARCHED fractional hits | rejected | <code>208-negative-SEARCHED-fractional-hits.pdl:10:71: HITS must be an integer</code> |
| 209 | PIQ, answer and other gates | SEARCHED negative hits | rejected | <code>209-negative-SEARCHED-negative-hits.pdl:10:71: expected a name, got '-'</code> |
| 210 | PIQ, answer and other gates | SAY missing tag | **ACCEPTED** | <code>INFO    gg-inert [opinion] @581..603: SAY is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness</code> |
| 211 | PIQ, answer and other gates | COUNT missing tag | **ACCEPTED** | <code>INFO    gg-inert @686..714: COUNT is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness</code> |
| 212 | PIQ, answer and other gates | COUNT empty | **ACCEPTED** | <code>INFO    gg-inert @686..707: COUNT is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness</code> |
| 213 | Clause order and repetition | LINK context after witness | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 214 | Clause order and repetition | LINK scope before context | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 215 | Clause order and repetition | LINK repeated SCOPE | **ACCEPTED** | <code>No diagnostic for this case.</code> |
| 216 | Clause order and repetition | PIQ clauses out of order | **ACCEPTED** | <code>No diagnostic for this case.</code> |

### Well-formed but false links

These demonstrate the documented round-14 limit. They are not counted as missed form errors.

| Test | Result | Meaning |
|---|---|---|
| Sun and Moon false equality | accepted, exit 0 | Fabricated test witness; the Sun is not the Moon. |
| opposite-sign pair | accepted, exit 0 | Two opposing-sign links on the same triple. |
| glass described as impairing itself (rerun with a supported source form) | accepted, exit 0 | Deliberately unsupported claim using a fabricated PMID. The original version, case 227, was rejected only because it used an unsupported string source on the witness. |

A clean validation result certifies neither truth nor joins between claims.

### Supplementary checks

| Test | Result | Details |
|---|---|---|
| EK compatibility form without final semicolon | accepted | <code>OPEN    def-open [ek:two:a] @630..667: ek:two:a has DEF NOT_WRITTEN (def: open) / OPEN    ek-hash-open [two] @581..669: EK two HASH &lt;not-computed&gt;: no hash until PDL open item 13e (hash granularity) is decided</code> Accepted compatibility extension, not strict EBNF. |
| P quote without span | accepted | <code>No diagnostic for this case.</code> Span is optional in 4.3. |
| P check without source | accepted | <code>WARNING p-source-required [tst:l1] @581..660: tst:l1 [P] check has no source</code> 4.4 item 3 requires a source specifically for [P] source_quote. |
| undecided link to undeclared Ek | accepted | <code>OPEN    ek-unresolved [tst:l1] @581..688: tst:l1 endpoint ek:tst:missing is not in the layer Ek</code> 3.6 says this is a countable open step. |
| signed +0 | accepted | <code>WARNING magnitude-zero [tst:l1] @581..683: tst:l1 has a signed magnitude of 0 / WARNING magnitude-zero @595..597: signed magnitude 0 is open (PDL question 9.14); the data writes '?'</code> Open question 9.14. |
| signed -0 | accepted | <code>WARNING magnitude-zero [tst:l1] @581..683: tst:l1 has a signed magnitude of 0 / WARNING magnitude-zero @595..597: signed magnitude 0 is open (PDL question 9.14); the data writes '?'</code> Open question 9.14. |
| Unicode minus in negative phase | rejected | <code>&lt;string&gt;:10:15: unexpected character '−'</code> Spec prose uses −; EBNF uses ASCII -. |
| GG statements alongside rejected link | accepted | <code>INFO    searched-absence @581..654: SEARCHED is scoped absence, not a sign and not a falsity / INFO    gg-inert @734..768: COUNT is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness / INFO    gg-inert [this is true] @769..810: SAY is GG-ring: it never changes a sign, never collapses a PIQ, and is never a witness</code>  |
| GIVEN collapsed negative | accepted | <code>INFO    held-at-question [tst:l2] @877..992: tst:l2 is held at ? for voting; PIQ:q is not collapsed to +</code>  |
| CRLF only comment swallowing | accepted | <code>No diagnostic for this case.</code> CR-only line ending; unspecified whether -- comments end at CR. |
| Python API: matching supplied span | accepted | No relevant diagnostic. |
| Python API: mismatching supplied span | rejected | <code>ERROR   span-bytes [tst:l1] @581..706: tst:l1 witness span does not match the supplied text</code> |
| Python API: label collision without override | rejected | <code>ERROR   ek-collision [ek:one:g] @679..715: ek:one:g label 'glass' also has E0 sense oewn-14905454-n and does not declare OVERRIDES</code> |
| Python API: label collision with override | accepted | No relevant diagnostic. |
| Copy of layers/pnp/o1-lclb036.pdl validated outside the checkout | rejected | 8 unresolved-Ek errors, because the CLI did not load the repository libraries. This fails safe (rejecting rather than passing); external integration needs to supply the library context. |

## 5. Plain-English gap

**9/9 plain-English lines were rejected** by <code>python3 -m pdl parse</code>. These are all nine blockquoted lines in sections 4 and 5 of docs/proposals/rd-pdl-walkthrough.md, copied without the Markdown quote marker. They cover the six L-numbered findings and the associated reading, question and search lines. The file containing all nine lines together was also rejected. <code>validate</code> rejected the same inputs with the same errors.

| Walkthrough line | Input (beginning) | parse exit | Error |
|---:|---|---:|---|
| 54 | <code>L72. Pathogenic HTT carriers (PreHD and manifest HD) show a lower DTI-ALPS index, r = 0.5, human....</code> | 1 | <code>plain-01.pdl:1:1: expected a statement, got 'L72.'</code> |
| 55 | <code>Reading [R]: ALPS is an indirect MRI index, not a flow measurement.</code> | 1 | <code>plain-02.pdl:1:1: expected a statement, got 'Reading'</code> |
| 65 | <code>L75. Mutant HTT is cleared from the brain extracellular space into CSF via glymphatic clearance, ...</code> | 1 | <code>plain-03.pdl:1:1: expected a statement, got 'L75.'</code> |
| 67 | <code>L280. Full-length HTT co-isolates with small extracellular vesicles from blood plasma of HD patie...</code> | 1 | <code>plain-04.pdl:1:1: expected a statement, got 'L280.'</code> |
| 71 | <code>Does one source follow the same HTT pool from brain ISF/CSF into blood, or measure CSF mHTT and b...</code> | 1 | <code>plain-05.pdl:1:1: expected a statement, got 'Does'</code> |
| 72 | <code>Searched: PubMed `(huntingtin OR mHTT) ∧ (CSF) ∧ (plasma OR blood) ∧ (efflux OR clearance OR tran...</code> | 1 | <code>&lt;string&gt;:1:18: unexpected character '`'</code> |
| 76 | <code>L283. NfL is joined across CSF and plasma, while mHTT is measured in CSF only; recorded phase no ...</code> | 1 | <code>plain-07.pdl:1:1: expected a statement, got 'L283.'</code> |
| 78 | <code>L294. Total HTT measured in CSF and plasma of the same 6 manifest HD patients, with a CSF:plasma ...</code> | 1 | <code>plain-08.pdl:1:1: expected a statement, got 'L294.'</code> |
| 80 | <code>L300. Oral branaplam 56 mg weekly lowers mHTT in CSF and HTT mRNA in blood in the same HD carrier...</code> | 1 | <code>plain-09.pdl:1:1: expected a statement, got 'L300.'</code> |
| combined | <code>all extracted lines</code> | 1 | <code>&lt;string&gt;:6:18: unexpected character '`'</code> |

Removing only the Markdown backticks from the search line still gave a rejection: <code>&lt;string&gt;:1:39: unexpected character '∧'</code>.

The gap covers every example in that document. That document contains two worked examples; it does not provide a separate plain-English example for each of the six actions. Under the strict grammar, <code>;</code> ends a statement, <code>,</code> separates list items and <code>:</code> separates identifiers. <code>!</code> is not a token outside strings. Supporting the Dec-26 direction would require a new syntax and a decision on how to preserve sources and readings.

## 6. Robustness

Each CLI command had a 12-second timeout. PDL 4.3 has no recursively nested statement structure, so nesting was tested with 10,000 unmatched nested parentheses.

| Test | Bytes | parse | validate | roundtrip | Details |
|---|---:|---|---|---|---|
| empty | 0 | exit 0, 0.049 s | exit 0, 0.042 s | exit 0, 0.040 s | 0 statements; byte-identical: yes |
| whitespace | 10 | exit 0, 0.042 s | exit 0, 0.042 s | exit 0, 0.052 s | 0 statements; byte-identical: yes |
| comment-only | 17 | exit 0, 0.054 s | exit 0, 0.055 s | exit 0, 0.044 s | 0 statements; byte-identical: yes |
| links-100 | 11,171 | exit 0, 0.051 s | exit 0, 0.051 s | exit 0, 0.049 s | 106 statements; byte-identical: yes |
| links-1000 | 107,471 | exit 0, 0.146 s | exit 0, 0.143 s | exit 0, 0.163 s | 1006 statements; byte-identical: yes |
| links-3000 | 323,471 | exit 0, 0.634 s | exit 0, 0.664 s | exit 0, 0.465 s | 3006 statements; byte-identical: yes |
| links-1000-single-line | 107,470 | exit 0, 0.154 s | exit 0, 0.150 s | exit 0, 0.148 s | 1006 statements; byte-identical: yes |
| long-string-1MB | 1,000,676 | exit 0, 0.194 s | exit 0, 0.167 s | exit 0, 0.161 s | 7 statements; byte-identical: yes |
| long-comment-1MB | 1,000,690 | exit 0, 0.045 s | exit 0, 0.041 s | exit 0, 0.040 s | 7 statements; byte-identical: yes |
| long-identifier-100KB | 100,618 | exit 0, 0.045 s | exit 0, 0.047 s | exit 0, 0.044 s | 7 statements; byte-identical: yes |
| long-ref-list-1000 | 8,800 | exit 0, 0.053 s | exit 0, 0.052 s | exit 0, 0.056 s | 8 statements; byte-identical: yes |
| many-witnesses-500 | 24,139 | exit 0, 0.054 s | exit 0, 0.059 s | exit 0, 0.058 s | 7 statements; byte-identical: yes |
| many-ek-terms-1000 | 38,883 | exit 0, 0.075 s | exit 0, 0.085 s | exit 0, 0.072 s | 1 statements; byte-identical: yes |
| nested-parentheses-10000 | 20,603 | exit 1, 0.052 s | exit 1, 0.049 s | exit 1, 0.051 s | <code>nested-parentheses-10000.pdl:10:21: expected a name, got '('</code> |
| unterminated-angle-repeated | 2,001 | exit 1, 0.040 s | exit 1, 0.042 s | exit 1, 0.040 s | <code>&lt;string&gt;:1:1: unterminated placeholder (expected &lt;token&gt;)</code> |
| strange-angle | 100,001 | exit 1, 0.043 s | exit 1, 0.043 s | exit 1, 0.059 s | <code>&lt;string&gt;:1:1: unterminated placeholder (expected &lt;token&gt;)</code> |
| integer-5000-digits-phase | 5,683 | exit 1 CRASH, 0.055 s | exit 1 CRASH, 0.068 s | exit 1 CRASH, 0.062 s | <code>ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 5000 digits; use sys.set_int_max_str_digits() to increase the limit</code> |
| float-5000-digits-phase | 5,685 | exit 0, 0.054 s | exit 0, 0.041 s | exit 0, 0.043 s | 7 statements; byte-identical: yes |
| integer-5000-digits-span | 5,687 | exit 1, 0.041 s | exit 1, 0.039 s | exit 1, 0.051 s | <code>integer-5000-digits-span.pdl:10:91: span bounds must be integers</code> |
| integer-5000-digits-hits | 5,654 | exit 1, 0.043 s | exit 1, 0.040 s | exit 1, 0.041 s | <code>integer-5000-digits-hits.pdl:10:71: HITS must be an integer</code> |
| magnitude-slightly-above-1 | 706 | exit 0, 0.045 s | exit 0, 0.044 s | exit 0, 0.044 s | 7 statements; byte-identical: yes; magnitude +1.000000000000000000001 was **accepted**: it rounds to 1.0 as a float. |
| reversed-declaration-order | 778 | exit 0, 0.042 s | exit 0, 0.043 s | exit 0, 0.042 s | 8 statements; byte-identical: yes |
| answer-before-everything | 933 | exit 0, 0.040 s | exit 0, 0.049 s | exit 0, 0.053 s | 10 statements; byte-identical: yes |
| compact-magnitude-overflow | 1,617 | exit 0, 0.052 s | exit 1 CRASH, 0.075 s | exit 0, 0.049 s | <code>OverflowError: int too large to convert to float</code> |
| last-statement-corrupt | 107,489 | exit 1, 0.140 s | exit 1, 0.168 s | exit 1, 0.146 s | <code>last-statement-corrupt.pdl:1011:1: expected a signed phase (+m, -m, or ?)</code> |
| underscore-int-span | 690 | exit 0, 0.039 s | exit 0, 0.043 s | exit 0, 0.037 s | 7 statements; byte-identical: yes; span <code>@1_0..20</code> was accepted, although the grammar asks for integers. |
| fractional-echo-invalid | 830 | exit 1 CRASH, 0.051 s | exit 1 CRASH, 0.057 s | exit 1 CRASH, 0.069 s | <code>ValueError: could not convert string to float: '0.0.0'</code> |
| piq-300 | 65,051 | — | exit 0, 0.242 s | — | 302 finding(s), 0 error(s) |
| piq-1000 | 216,251 | — | exit 0, 1.507 s | — | 1002 finding(s), 0 error(s) |
| negative-3000-with-searches | 331,061 | — | exit 0, 0.442 s | — | 102 finding(s), 0 error(s) |
| links-10000 | 1,079,471 | — | exit 0, 2.534 s | — | 2 finding(s), 0 error(s) |

Additional seeded mutation run (seed 20261229): **1500** truncations, deletions and single-character substitutions of existing files and test documents. 903 raised ParseError, 3 produced gate errors, 594 were accepted, 0 raised unhandled exceptions, and 0 parsed documents failed to round-trip. Many mutations only remove or alter comments or text inside strings, so an accepted mutation is not necessarily valid or invalid grammar.

No timeouts occurred. Empty, whitespace-only and comment-only documents are accepted as empty documents, which the grammar allows. The 10,000 nested parentheses were rejected cleanly. Reversed dependency order between statements is accepted and resolves correctly. The failures found are unhandled exceptions on extreme numbers and malformed EXTRA_R values, plus the rounded out-of-range magnitude.

## 7. Verdict

**Not yet up to snuff to confirm as the adopted parser and gate for the strict v0.4.1 truth core.** The existing 35 tests pass, all seven tracked files round-trip, all 13 statement forms have passing examples, and normal files are fast and stable. However, the validator lets through form errors that its own section 4.4 says it should catch or that undermine identifier integrity: undeclared E0 terms, cross-layer Ek use without <code>USES</code>, conflicting duplicate IDs, and signed compact statements without witnesses or declared terms. It also rejects one documented witness-source form.

It can honestly be described as a **working parser and lossless serializer for the existing KBL files**, and used as a **non-blocking sidecar**. If Steven still wants to confirm adoption now, the wording should be limited to that role and name these gaps.

Open steps before calling it a strict truth-core gate:

1. Apply the LINK gate to compact statements, including expanded ones.
2. Reject or openly flag unresolved E0 terms, malformed endpoint identifiers and cross-layer terms, and reject duplicate definitions.
3. Check the lexical forms of sources, synsets and pins, and check that LAYER and EK pins agree.
4. Support string sources on witnesses, or amend the grammar to match the implementation.
5. Convert unhandled numeric exceptions into parse errors and compare magnitudes exactly against [0, 1].
6. Decide whether clause reordering and other currently accepted deviations are allowed, and make the grammar and parser agree.
7. For native fleet integration, provide a way to validate a file outside the checkout with the repository's libraries; currently such a file fails with unresolved terms.

Caveats that remain even after those fixes:

- **Plain-English PDL is not supported.** All 9 plain-English lines from the Dec-26 walkthrough were rejected.
- **The gate checks form only.** It does not establish meaning, truth, or joins. Quote-byte checks happen only when a caller supplies source text; the CLI reported the four spans in the existing pnp file as unchecked.
- **PDL v0.4.1 remains a draft.** Ek hashes remain open (item 13e); this test did not separately exercise HTML conversion or the collapse CLI beyond the existing unit tests.

## Reproduction

From <code>/workspace/og-fleet-share/drafts/pdl-kbl-integration/parser-test</code>, run these in order:

```sh
python3 -B run_cases.py
python3 -B run_extra.py plain
python3 -B run_extra.py robust
python3 -B run_detail.py
python3 -B run_more.py
python3 -B make_report.py
```

Inputs are under <code>parser-test/mirror/cases/</code> and <code>parser-test/mirror/robust/</code>. Raw results are the <code>*.json</code> files in <code>parser-test/</code>.
