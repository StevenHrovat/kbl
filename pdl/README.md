# PDL v1 library (proposal)

A clean-room Python 3 parser for [PDL v0.4.1](../docs/PDL-v0.md). Standard library only. This package is a proposal; it does not change the v0.4.1 text, the desks, or the harness. The write-up is [P-009](../docs/proposals/P-009-pdl-v1.md).

```
python3 -m pdl parse layers/rd/ek.pdl
python3 -m pdl validate layers/pnp/o1-lclb036.pdl
python3 -m pdl roundtrip e0/pin.pdl
python3 -m pdl to-html layers/council/ek.pdl
python3 -m pdl from-html page.html
python3 -m unittest pdl.tests.test_pdl_v1
```

Stages, in order: tokenizer, parser, optional syntax transforms, then the postprocessors `ek_bind`, `g0_root`, `piq_collapse` (only when a quarter-turn is requested), and `gates`.

Created with AI assistance.
