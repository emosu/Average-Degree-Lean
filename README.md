# Independent Lean check of Vizing_two_bounds_V6

All 26 numbered results have complete Lean proofs. These are the 21 lemmas, both numbered claims, Proposition 6.4 and the two main theorems. The report and Status.csv give a statement-by-statement index. Conjecture 1 provides background.

The SHA-256 of the TeX input used for the line references is 9532ad731984370003bb898ff5c87738f19f5fc60122c88de0da47ad85f80830.

The formalization was written from the supplied V6 manuscript. No previous Lean verification of this or a similar manuscript was consulted or imported. The graph, coloring and probability spaces are developed in V6. The external mathematical library is stock mathlib.

## Verification order

This release continues the independent V6 derivation. The order was Claim 5.1, Claim 8.1, Lemma 3.5, Lemmas 4.1, 4.2 and 4.3, followed by Theorem 1, Lemma 6.3, Proposition 6.4, Lemma 6.5 and Theorem 2. Only complete results receive credit in the register.

## Reproduce

Use Lean 4.19.0 with the mathlib commit in lakefile.toml. From the directory containing this file, run

```sh
lake update
lake exe cache get
lake build V6
lake env lean Audit.lean
lake env lean Statements.lean
```

The first two commands require access to the dependencies unless already available locally. The check recorded here ran the Lean executable directly against a local installation of the pinned dependencies. The network bootstrap was not tested. The package does not bundle dependencies or precompiled proof objects. Some of the finite case proofs require substantial elaboration time. If memory is limited, use a lower job count.

A second route is available for a prepared Lean installation with mathlib and its dependencies on LEAN_PATH. Run `python verify.py` using Python 3.9 or newer. This builds all sources in a fresh temporary directory and then runs the audit and signature queries. It uses only the Python standard library and the installed Lean executable. The supplied scripts do not require an earlier project.

## Read the formalization

- V6.lean imports all 590 source modules through their dependency graph.
- V6/Graph.lean and V6/Color.lean define simple graphs, criticality and proper partial edge colorings. Fin D is the palette of D colors.
- V6/Global.lean defines the main targets as propositions. V6/Theorem1.lean proves the unrestricted local and average-degree statements. The earlier argument for D ≤ 35 is combined with the two sums of squares for D ≥ 36. V6/Theorem2.lean proves the strict large-degree bound with a uniform existential threshold. The value 20,000 is sufficient only for the last arithmetic step.
- V6/Level.lean constructs the failure set and witnesses. V6/LevelBounds.lean assembles the fixed and unbounded estimates of Lemma 6.2.
- V6/Claim51.lean and V6/Claim81.lean prove the two four-label contradictions. V6/PairChoice.lean handles selection in the fixed case.
- V6/Lemma35.lean combines the path counts into the two bounds on marks with an explicit uniform error. V6/Lemma41.lean and V6/Lemma42.lean give the two bounds for walks, including short moves. The top-level declaration types are recorded in evidence/Statements.txt.
- V6/InitialRaw.lean proves the reduction of weighted walks to triples of a terminal and two colors. V6/InitialNumericGraph.lean gives the unaveraged costs for all failures and for marks. V6/InitialSaving.lean bounds the first loss for the actual terminal counts. V6/PostBound.lean combines the direct and joint estimates, and V6/Lemma43.lean obtains both expectations with the remaining test counts eliminated.
- V6/UniBase.lean fixes the same colorings and rates for the two walk counts. The comparison holds at each blank before averaging. The first energy uses a maximizing choice for the intermediate contribution. The second uses the failure term and a mark correction. V6/UniSum.lean converts their combined estimate to the exact integer inequality.
- V6/Lemma63.lean proves uniform thresholds independent of the graph and the palette. V6/JointEvent.lean states both bounds with one z and all bounded weights. V6/JointBoth.lean chooses a layer and bounds the walk with weight L₀. The proof absorbs the omitted edge costs in expectation before applying Markov's inequality. V6/JointReserve.lean gives the product law for the fixed range. The reserve can determine the level.
- V6/Proposition64.lean proves both uniform statements. V6/FailFixedProduct.lean constructs the random reserve experiment. V6/FailLargeBound.lean proves the bounded packing assertion via four paths. V6/FailLargeCombine.lean combines the counts and absorbs all errors. The admissible weight in the proof is bounded by the positive part of the deficiency minus one and by αΔ, which covers the paper's domain.
- V6/Lemma65.lean defines L as R plus ℓ and proves the marks bound directly. See V6/FailMarks.lean for the conversion between the two averages.
- V6/AsChoice.lean selects a largest subset of the neighborhood satisfying the joint estimates. This relaxes the manuscript's maximization over actual realizations. Every retained realization is eligible. V6/AsChoiceFixed.lean and V6/AsLargeRoot.lean transfer the mean bounds to this single set.
- V6/AsThreshold.lean chooses the cutoff from a tolerance before quantifying over graph size. V6/AsPrimaryTotal.lean, V6/AsAuxSmall.lean and V6/AsMark.lean bound the main, auxiliary and mark terms. V6/AsUpper.lean applies the strict final comparison. The three error allowances sum to 3101 times the tolerance times the graph order.
- Audit.lean traverses every theorem declaration in every imported V6 submodule. It rejects axiom dependencies outside propext, Classical.choice and Quot.sound. It also checks the number of imported modules. The environment includes compiler-generated metadata for lambda lifting and specialization. These names are counted separately and none is permitted as a dependency of a theorem. The declaration count includes compiler-generated auxiliary facts.
- Statements.lean displays selected formal types, including all result references in the CSV. Expand definitions and structures in the cited source modules to inspect bundled assumptions.
- evidence/ contains per-module build records, the audit output, signature output and the compiler's linter diagnostics. SHA256SUMS lists the files delivered before packaging.

## Reading the status register

VERIFIED means the cited Lean proofs cover the stated conclusion with the hypotheses of the paper, or prove a stronger statement. Matching an English or TeX statement to its Lean type is a mathematical review. The kernel checks the formal statement. The identifier Base.admit in RetainBase.lean and in FailSelectBase.lean names a proved construction of an admissible opening. Both names have individual axiom queries. There is no use of the admit tactic. Both main statements can be checked directly using the axiom queries in Statements.lean. No proof placeholders or project axioms are used.

The register uses the first page of each statement in the supplied 50-page PDF and the first source line of the corresponding environment. Conjecture 1 is background. It is excluded from the count.

