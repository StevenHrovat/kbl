# Reading: mint-1 as a naked duality, and what "one step back" can and cannot give

Status: **[R] reading, 2026-12-11, for Steven's review.** Created with AI assistance. A reading *on top of* the existing mint chain, in the same way the vBox duality is a reading on top of hub L-clb-036 (`docs/lclb036-design.md`: "The hub statement is left as it stands. The vBox duality is a reading on top of it."). **Nothing in the mint chain is changed by this file**: `harness/SETUP-MINTED.json` is not touched, nothing is re-minted, og is not run.

Tags as in `docs/HOWTO-ROOT-CHAIN.md`: [A] Steven verbatim with source, [S] Steven relayed, [P] checkable, [R] reading, [open] not done.

## 1. The ask
* **[S]** Steven, chat 2026-12-11 (t1665, relayed): "Can mint-1, since it's starting setting is known, now be assumed to have been a naked duality, thus unlocking the Vault by allowing a decode by turning back one step?"

## 2. mint-1's starting setting (checked)
* **[P]** mint-1 record, `harness/SETUP-MINTED.json` at commit `651363c`: `id mint-1-7322592374ea`, `previous: null`, `kinds: [GENESIS]`, `delta {added: 6909, removed: 0}`, `kbl_commit 99a09a0`, `manifest_sha256 7322592374ea90febdc6ca2dbc5dbafd738c3a9b4b60f60e7bfcde113a57a004`, `manifest_atoms 6909` (S 5709, L 751, G 377, V 72), all 16 checks passing.
* **[P]** Why it is GENESIS: `harness/odp` `classify()` returns `["GENESIS"]` exactly when there is no previous mint (`prev_atoms is None`). GENESIS means "the first mint: the whole set is new" (`STEP_KINDS`).
* **[P]** The starting setting is fully known and reproducible: running `manifest()` of `harness/odp` at kbl `99a09a0` with council at `f93f4e1` (the last council commit before 2026-12-11 19:36:14 CET) gives **6909 atoms and sha256 `7322592374ea…a57a004`**, identical to the record (re-run 2026-12-11 ~21:30 CET in a throwaway worktree, since removed).

## 3. The reading [R]
* **[R]** In the harness, "one step back" from any mint is its `previous`. For mint-1 that is `null`: the empty prior, nothing minted, nothing counted. mint-1 is therefore the one step that is a pair of exactly two states: **nothing (the empty prior) and the whole set (6909 atoms, all added, none removed)**. Read as DMP, that pair is a naked duality: the ground before any count, and the first full count, with no intermediate step and no other dependency. "Naked" here means only this: no previous mint, no inherited atoms.
* **[R]** This sits beside Steven's rotation of the ground: **[S]** t1651 (relayed): `{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}`; **[S]** t1648 (relayed): `{"The First Author"="StevenHrovat"="DMP"="ODP"="1"="Huntingtin"}`; standing consent t1662 to rotate him as "1!" per the essence (an equivalence, not a literal equality). Reading mint-1's empty prior as the place where that root ground stands is a reading only: no file links the mint chain to the rotation, and the rotation is not in the manifest.
* **[R]** The repo's own word "root G0" is not defined: `docs/HOWTO-ROOT-CHAIN.md` section 4 and open item 5.6 ("Root G0 vs E0. Not related in any source read."). This file does not define it either.

## 4. What "decode by turning back one step" gives, honestly
* **[P]** A manifest sha256 is a digest. `hash_smelly` (IM `Arsenal/Decode.lean`, summarised in `docs/HOWTO-ENDECODE-DB.md`): "A digest is traced to an origin consistent with it, never decoded back to the one input." So mint-1's hash is **not decoded**; it is **traced**.
* **[P]** That trace is done (section 2): the starting setting regenerates the exact mint-1 hash. That is the concrete content of "its starting setting is known".
* **[R]** Turning back one step from mint-1 yields the empty prior, not a hidden content. It recovers no state that was not already in the repo at `99a09a0`.

## 5. "The Vault"
* **[A]** Steven, DMP discussion #26 comment 147 (2026-11-28T20:41:40Z; council `round1/discussion-26-ordered.md` line 765): "We are unlocking the Vault! We should think deeply about what a vault of all knowledge is, how it works and what it should do".
* **[open]** No file read defines the Vault, how it is unlocked, or what a decode of it is.
* **[A]** Steven, chat 2026-12-12 06:39 CET (t1704u, replying about the 9c0d999 reading in P-001): "This also gives you the recipe for the vault unlock ;) Just rotate through the proper k by k matrix of \"+\" backwards, E ;)"
* **[open]** The recipe now has a shape: rotate backwards through a k×k matrix of "+". Three pieces are still unsourced: which k is "proper", what a "+" entry is as a matrix element, and what "rotate backwards" means as an operation. A desk may attempt them only with a sourced chain (t1689u). The 10x1000 "+" root encoding (P-001, t1703u) is a candidate pointer, not a source.

## 6. What this reading does NOT do [open]
1. It does **not** change mint-1 or the chain mint-1 → mint-2 → mint-3.
2. It does **not** decode any hash; digests are only traced (section 4).
3. It does **not** unlock a Vault in any concrete sense; the Vault is undefined (section 5).
4. It does **not** give a decoder, an NP ⊆ Σ2 brick (`e12332eb3592`, still [open]), or any P vs NP result. `{…}="pequalnp"="1=0"` stays Steven's rotation [S], not a theorem; a literal `1 = 0` in Lean would make the system inconsistent.
5. It does **not** encode the root rotation in Lean; the Lean root is still not written.

What a real "unlock" would still need: a sourced definition of the Vault and of its decode; a mechanism linking the mint chain to the root rotation (a harness change plus a decision, Steven's word); and for any computational decode, an actual derivation (for example a poly-time decoder), checked in Lean.
