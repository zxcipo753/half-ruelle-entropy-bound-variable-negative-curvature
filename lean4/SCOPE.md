# Scope of the fixed-operator implication

Qian Peng and Peiwei Wu  
Sole corresponding author Qian Peng <qianpeng@student.unimelb.edu.au>

[Manuscript](https://doi.org/10.5281/zenodo.25679154) · L272 · `paper_complete: false`

The read-only source `main.tex` still gives an older Gmail address for Qian Peng in the title footnote. This bundle uses the current corresponding address above. The manuscript files remain separate.

## Which data stay fixed

The correction concerns 255-P0-1. The former endpoint let the operator data disappear when one projected onto an entropy inequality. In particular the empirical word construction could choose the active coordinates, testing functional and rank-one reset to fit the marginal law. A KS bound alone cannot certify propagation of a specified quantum system.

In `fixedOperatorKS`, V is a complete complex inner product space. At each diagonal index k the unit state ψₖ, contractive cutoff Pₖ, unitary Uₖ and map Qₖ from real functions on X to operators are common to every accuracy η and block length T. The theorem takes B as input and requires the identity

> B(η,T,k,i) = Uₖᵀ Qₖ(q(η,T,i)).

Here the superscript T denotes the T-th power. The test functional is exactly `innerSL ℂ ψₖ`, linear in the argument after ψₖ. The same Pₖ occurs on the right of every word and in the exterior estimate. The joint conclusion retains the observed score of these products for every budget-admissible c and also gives the KS lower bound. This identifies which operators the score theorem concerns. No inference from KS to existence of physical data is claimed.

The requirements are an idealized specialization. `IsPartition` requires the letters to sum to the specified unitary, to satisfy Σᵢ ‖Bᵢv‖² ≤ ‖v‖² for every v, and to satisfy ‖Σᵢ zᵢBᵢ‖ ≤ 1 throughout the complex unit polydisk. These last two conditions are separate. The paper allows a cutoff in the sum and asymptotically small norm losses. Its estimates do not automatically imply these exact requirements. There is no claim that Qₖ has a pseudodifferential calculus, that Pₖ is a spectral projection or that a physical realization exists. A contractive cutoff can itself have rank one. No converse after discarding the fixed data is asserted.

## The score calculation

* `wordOp`, `wavePower` and `occupationInsertions` expand the ordered power with the first letter on the right and sum a fixed insertion over its possible sites. `exteriorError` and `occupationError` control the insertion average. These algebraic and norm estimates apply on more general spaces.
* In `operatorScore`, the energy inequality gives the individual letter bound. The unitary sum identifies the powers acting on the two exterior states. Their uniform errors up to N must tend to zero, and the real one-letter matrix elements must converge to αᵢ. These inputs yield normalization and the occupation limits. The conclusion includes convergence of `observed` to Σᵢ αᵢ cᵢ as well as its nonpositive limiting sign.
* `Disperses` asks for the fixed ordered products times P to have norm at most exp(Nε) times the product of exp(−Jᵢ/2), eventually for every ε > 0, uniformly over words. `absorbRemainder` derives this from a supplied diagonal estimate with common factor exp(R), additive remainder exp(−D), N → ∞, R/N → 0 and D/N → ∞. It uses finiteness of the alphabet. Obtaining that diagonal from estimates at arbitrarily large fixed K remains external.
* `stripEstimate` bounds the actual matrix polynomial using polydisk contraction, the unit state and the cutoff. The score budget is Σᵢ exp(cᵢ) exp(−Jᵢ/2) ≤ 1. On the right edge the discount cᵢ − ε pays for the common word loss. The scalar lemma `polynomialStrip` uses three-lines interpolation and two Schwarz estimates. `interpolatedScore` takes the length limit at fixed small positive s, sends s to zero and removes ε. Only the scalar and algebraic lemmas have general coefficient or normed-space interfaces.

## Explicit converse tests

In `rejectReverseOperatorScore`, V = ℂ, ψ = 1, P = I, U = I and both letters are I/2. The partition passes the full polydisk and energy tests. Write L = log 2. The fixed costs are (3L,L) and the masses are (1/2,1/2), so the mean half-cost equals the entropy L. For **every** c in the budget the limiting mean is nonpositive and the actual occupations converge to it. The all-zero word has norm 2⁻ᴺ. At ε = L/4 its allowed bound would be exp(−5NL/4), strictly smaller at every positive length. Thus even the optimized family of conclusions fails to recover dispersion with the operators held fixed.

In `rejectReversePolydisk` the multipliers are (1+i)/2 and (1−i)/2. They sum to one and preserve total squared norm. The same score and occupation conclusions hold. Dispersion again fails, and coefficients (1,i) produce the multiplier 1+i of norm √2. This isolates why square-sum control does not replace the polydisk hypothesis.

`rejectBanachRankOneReset` works in Mathlib's actual ℓ¹(ℕ,ℂ). For the first two coordinate vectors x,y, the reset C(v) = (v₀+v₁)(x+y)/2 identifies x and y and kills x−y of norm two. Hence C is not an isometry. The norms of x+y and x−y are both two, contradicting the parallelogram identity for any compatible complex inner product. This excludes the original ambient norm independently of what is required of a cutoff. It does not rule out all Hilbert-space models of a given marginal law.

## Entropy and remaining boundaries

The measurable partition is fixed for each η before T tends to infinity. The assumptions on q, prices, exceptional sets and supports are stated in `fixedOperatorKS`. `smoothCost` bounds the integrated price by H_T + log 2 + Tη. `floorMean` bounds the mean support infimum below by T∫j₁ − 2Tη. Applying the score result with cᵢ = Jᵢ/2 + log pᵢ yields ∫j₁/2 ≤ H_T/T + 2η + log(2)/T. The proof uses the invariant suffix law, subadditivity and Fekete convergence for the name entropy, then the extended supremum over finite measurable partitions and η ↓ 0.

`binaryFixedKS` instantiates this argument on the fair one-sided binary shift. The common map sends g to its integral times I on ℂ. The unitary and cutoff are identities. This gives log 2 ≤ ks, with no upper bound on the supremum claimed. The examples in `Witness` and `Shift` separate the fixed classical tube and moment hypotheses from rate equality.

**Conditional status of totalDeficit.** This implication in `Spectrum` takes a measure-preserving system, a measurable partition, the classical tube bounds and two integral identities as hypotheses. It deduces ∫(D−2h) ≤ 0. It constructs no ergodic decomposition. If the system is discarded one can choose an auxiliary Bernoulli law to fit suitable scalar totals. The projected inequality carries no claim of independent spectral or dynamical evidence. The variance identity likewise uses a supplied cross-moment condition.

The geometric construction of the flow, unstable determinant and Lyapunov identity, smooth annular symbols, quasimode estimates, long-time dispersion, metric deformation and the all-time Walsh formula remain outside this formalization. Theorems 1 and 3 of the manuscript remain incomplete in Lean. The Python diagnostics cover finite instances only. Kernel replay verifies the formal statements and gives no independent referee grade.
