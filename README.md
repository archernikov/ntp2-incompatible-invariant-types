# ntp2 incompatible invariant types

**In an NTP₂ theory, must two invariant types with the same Morley sequence type over the base be compatible?** No. This Lean 4 project proves Theorem 1.1 of *Incompatible invariant types with the same Morley sequence type*, giving a negative answer to [Pierre Simon’s Question 2.6](https://arxiv.org/pdf/1708.00182#page=4).

There is a complete $\aleph_0$-categorical NTP₂ theory in a finite relational language, a countably infinite model $M$, and a family of $2^{2^{\aleph_0}}$ global one-types, each finitely satisfiable in $M$. They all have the same Morley sequence type over $M$. For every two distinct types there are formulas, one in each type, whose conjunction forks over $M$ **for every choice of the two parameter tuples with their prescribed types over $M$**.

[Read the statement](Challenge.lean) · [Open the proof](Solution.lean) · [Check the build and axioms](VERIFICATION.md)

```lean
import Solution

#check Simon.incompatible_invariant_types
#print Simon.MainResult
#print axioms Simon.incompatible_invariant_types
```

## What the statement checks

The comparison theorem is `Simon.incompatible_invariant_types : Simon.MainResult`. It has no hypotheses. The [statement in the solution](Simon/MainStatement.lean) uses only Mathlib.

| Mathematical assertion | Lean formulation |
| --- | --- |
| The same countable model witnesses every clause | One existential quantifier binds the language, the model, its structure and the entire family. The theory is `K.completeTheory N`. |
| Countable categoricity | `Infinite N`, `Countable N` and Mathlib’s `Cardinal.Categorical` at ℵ₀. |
| NTP₂ | `NTP₂` quantifies over formulas of all finite arities and infinite arrays in every model of the theory. Finite consistency along every path forces a jointly realizable selection of any prescribed finite size in some row. |
| Size of the family | `Index` is the power set of Cantor space, `Set (ℕ → Bool)`. `Represented` gives an injection into the complete one-types over a single common elementary extension. |
| Global coheirs | For each index, an ultrafilter on the model selects a formula precisely when its trace belongs to the ultrafilter. `Coheirs` gives a complete type and finite satisfiability in every elementary extension. `Invariant` compares parameters across extensions. |
| Common Morley sequence type | `CommonMorley` proves existence at every finite length. Any two such sequences of equal length agree on all formulas over the model, even for different indices and in different extensions. These finite restrictions determine the ω-type. |
| Pairwise incompatibility | `Incompatible` allows every joint placement preserving the two marginal types. In a further elementary extension the conjunction implies an instance of a single formula. `DividingWitness` supplies an indiscernible sequence over the base beginning with its parameters, with pairwise inconsistent instances. |

The order of the two indices selects which type gives the positive color. Reversing the order just exchanges the two formulas. No independence hypothesis is imposed on the two tuples. The statement uses domains in Lean’s `Type 0`. The transfer theorem for NTP₂ also works for models in larger universes.

## How the construction works

A point is a finitely supported function from the rational levels to the natural numbers. Two points lie in the same ball at level $t$ when they agree below $t$. A coloring at that level is constant on each such ball. Binary paths give omitted branches through these balls. Every subset of the paths specifies which branches receive color one.

The coheirs agree on points of $M$, and their Morley sequences have strictly decreasing levels above the proper levels of $M$. This fixes the same finite diagrams over $M$. A branch on which two indices disagree supplies two opposite color requirements. After any permitted move of the parameters, these requirements and an upper bound on the coloring level force it into an interval. A sequence of disjoint intervals witnesses dividing.

| Proof step | Files |
| --- | --- |
| Countable model, extension properties and coding by branches | [Model](Simon/Model.lean), [Branches](Simon/Branches.lean) |
| Finite language and preservation of first-order formulas | [LanguageDefs](Simon/LanguageDefs.lean), [Diagram](Simon/Diagram.lean), [Language](Simon/Language.lean) |
| Finite types and countable back-and-forth | [FiniteTypes](Simon/FiniteTypes.lean), [BackForth](Simon/BackForth.lean), [Categoricity](Simon/Categoricity.lean) |
| NTP₂ via finite rectangles, first for singletons and then tuples | [Single](Simon/Single.lean), [ColorsThin](Simon/ColorsThin.lean), [Reduction](Simon/Reduction.lean), [Theory](Simon/Theory.lean) |
| Complete types and finite Morley products | [Coheir](Simon/Coheir.lean), [Morley](Simon/Morley.lean), [MorleySemantics](Simon/MorleySemantics.lean) |
| Moving parameters and witnessing dividing | [Margins](Simon/Margins.lean), [Intervals](Simon/Intervals.lean), [Opposite](Simon/Opposite.lean), [DivideSemantics](Simon/DivideSemantics.lean) |
| Construction and passage to arbitrary elementary extensions | [Family](Simon/Family.lean), [IntoPower](Simon/IntoPower.lean), [Transfer](Simon/Transfer.lean) |

## Build

The toolchain and all package revisions are pinned. With Lean installed through elan, run

```sh
lake exe cache get
lake build Solution
lake env lean scripts/Audit.lean
```

For the separate comparison, see [verification instructions](VERIFICATION.md). The only `sorry` is the deliberate placeholder in the independent challenge. The solution does not import it.

## Scope and provenance

The target is Theorem 1.1 of the December 30, 2026 draft. The proof uses an explicit model and finite diagrams. It does not separately state syntactic quantifier elimination or the general cardinal upper bound. The additional assertion about heirs of finite Morley powers in Section 5 is outside this target.

Artem Chernikov is the project author and maintainer. The draft acknowledges ChatGPT and Codex assistance. Codex developed and tested the Lean proofs. [Project metadata](formalization.yaml) records the source digest, scope, automation and review status.

[Apache License 2.0](LICENSE)
