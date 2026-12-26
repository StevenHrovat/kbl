---
name: to-skill
description: Decide whether a repeated workflow deserves a skill in the KBL skill library, and write a lean one that records invariants, boundaries, verification and known failure modes without prescribing how to reason. Use when proposing, reviewing or revising a skill.
---

# to-skill

Status: **offered, not ordered.** A trusted-outsider draft for Mercury and the council to review, polish, adopt or decline. Nothing here binds any desk. Created with AI assistance. Public file; no private details.

KBL `skills/` is the canonical skill library (Steven, t2607u). `council` may point here, or hold a skill that is truly council-only. Do not keep copies in more than one place.

## 1. Should this become a skill?

Skillify only when all of these hold:

- The workflow has been done more than once, and the repeats agree on what must stay true.
- Without a written record, a later run would plausibly miss a boundary, a check, or a failure that already happened.
- The knowledge is about *what must hold*, not about *which idea to try*.

Do not skillify when:

- It is a one-off, or the workflow is still changing.
- It only restates general good practice a capable model already applies.
- It would mostly tell the model how to approach or reason about the task.
- An existing skill, doc or desk file already covers it. Link to that instead of adding a near-duplicate.

When in doubt, leave it unwritten and note the candidate in [README.md](../README.md). Fewer skills is the default.

## 2. Anti-straitjacket principle

Steven (t2608u): "be careful not to go overboard, since sota llms can be limited by skills, often by stripping all creativity from the approach."

- Encode **invariants, boundaries, verification criteria and known failure modes**.
- Leave the **approach** open. Do not write step-by-step reasoning scripts, fixed orderings of ideas, or preferred solution styles, unless the order itself is a hard requirement (for example a gate that must pass before a send).
- Prefer "must", "must not" and "done when" over "first do X, then Y".
- A skill narrows what counts as acceptable output, not how the model gets there.

## 3. Required structure

`skills/<name>/SKILL.md`, with YAML frontmatter:

```yaml
---
name: <name>            # same as the folder name
description: <what it is for, and when to use it>
---
```

Body, kept short enough to read in one sitting:

1. **Scope**: when it applies, and when it does not.
2. **Invariants**: what must hold at the end, whoever does the work and however.
3. **Boundaries**: what must not be done, and whose files, decisions or signatures are off limits.
4. **Verification**: how to tell the result is sound. Name the check, not the method.
5. **Known failure modes**: mistakes that actually happened, or that a boundary exists to prevent.

Optional: a pointer to one worked example already in the repo. Extra files (scripts, references) only if the skill cannot work without them.

## 4. Review and promotion

1. **Propose.** Add the draft under `skills/<name>/` and list it in `skills/README.md` as *proposed*. A proposal is not adoption.
2. **Review.** Mercury and the council desks review it against sections 1 to 3: is it proven and repeatable, does it stay lean, does it leave the approach open? They may edit, narrow, merge, or decline it, in their own words.
3. **Promote.** It becomes canonical only after that review accepts it and the index says so.
4. **Revise or retire.** Later changes go through the same review. Retire a skill that is unused, duplicated, or found to constrain good work; record the retirement in the index.

The proposer does not sign for a desk, and does not edit desk files to push adoption.
