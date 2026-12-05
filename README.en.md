# EthicsIR

[![CI](https://github.com/1105623876/EthicsIR/actions/workflows/ci.yml/badge.svg)](https://github.com/1105623876/EthicsIR/actions/workflows/ci.yml)

[中文](README.md) | English

When methods, facts, and other relevant conditions are matched, does intervening in an action you are already involved in require less justification than intervening in one originally unrelated to you? EthicsIR formalizes the affirmative answer as a single axiom in Lean 4, characterizing which comparisons it forces and which scoring models it rules out.

Respect minimalism provides the philosophical background: recognizing others' standing to form their own worldviews and value judgments. The justification of concrete acts, admissible reasons, and real-world consequences belong to practical ethics. This project studies the action structure in between.

## Actions and Comparisons

- A basic action records its content, actor, and a finite list of target role slots. Zero target slots give `X_A`; one gives `Y_AB`. An intervention records `prevent` or `support`, its method, the intervener, and the full target action.
- `t.involves a` denotes `a ∈ S(t)`. Membership is determined strictly by actors and target slots. Noise from playing a piano belongs to the case's realized facts and does not automatically make listeners targets of the action.
- `L` assigns a value to a complete case (action plus facts). The ethical axiom `Law` fixes the outer intervention's kind, method, and realized facts while allowing simultaneous renaming of the intervener and agents in the target; the target's full history and repeated-role structure must match. `OneFixedLaw` examines what remains provable when comparisons hold either the intervener or the target fixed.

## Main Results

| Question | Lean-Verified Result |
| --- | --- |
| Self-defense vs. third party | In matched responses to `prevent_B(X_A)`, A faces a strictly lower justificatory burden than an uninvolved C. |
| Proxies and prior interventions | Any finite number of proxy layers preserves inner subjects. After B prevents A, B carries a lower burden than an outsider C when both propose the same support in the next step; whether B's second step is cheaper or costlier than B's first step depends on the model. |
| Which strict comparisons are forced? | For any two given cases, every lawful assignment orders them strictly if and only if the chosen matching rule compares them directly. Three levels suffice to build countermodels for every unforced comparison. |
| Can burdens accumulate monotonically? | A single lawful model can produce `0 → 1 → 0` across two consecutive layers. On any totally comparable scale, if the matched self-intervention pairs for two agents are available, universal monotonicity of interventions contradicts the axiom. |
| Double prevention, support vs. prevention | Double prevention is syntactically distinct from the original action; lawful models can score them equal or different. Support and prevention can be tied or ordered in either direction. |

For full derivations, numerical countermodels, why an actor-weighted matrix violates `Law`, and how successive interventions compare, see [REPORT.md](REPORT.md) (in Chinese).

## Reproduce

This project pins Lean **4.19.0** (see `lean-toolchain`), imports only its own modules and Lean's bundled `Std`, and has an empty dependency manifest. Install the matching toolchain via [elan](https://github.com/leanprover/elan) or the [official release](https://github.com/leanprover/lean4/releases/tag/v4.19.0), then run from the repository root:

```sh
lean --version
lake clean
lake --wfail build
```

To inspect the logical axioms used by the theorems and evaluate an outsider preventing another agent's act in the binary model (expected output: `1`):

```sh
lake env lean --stdin <<'LEAN'
import EthicsIR
open EthicsIR
#print axioms selfDefense
#print axioms forced_iff_direct
#print axioms not_all_interventions_monotone
#eval binary (⟨.intervene .prevent () 1 (.selfAct () 0), ()⟩ : Case Nat Unit Unit Unit)
LEAN
```

## File Map

| File | Contents |
| --- | --- |
| [Action.lean](EthicsIR/Action.lean) | Action syntax, subject membership, renaming, depth, and arbitrary-length intervention chains |
| [Core.lean](EthicsIR/Core.lean) | Matching conditions, comparison scopes, the ethical axiom, and feasibility domains |
| [Consequences.lean](EthicsIR/Consequences.lean) | Self-defense, prior-intervener advantage, and impossibility of universal monotonicity |
| [Models.lean](EthicsIR/Models.lean) | Satisfiability, freedom of basic-action scores, and exact characterization of forced comparisons |
| [Countermodels.lean](EthicsIR/Countermodels.lean) | Matrix check, same-round vs. cross-round comparisons, weakened axioms, and concrete countermodels |
