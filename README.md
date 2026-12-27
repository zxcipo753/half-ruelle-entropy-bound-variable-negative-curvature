Archive: https://doi.org/10.5281/zenodo.25679154 (Concept DOI: https://doi.org/10.5281/zenodo.25679153)

# The half-Ruelle entropy bound for quantum limits in variable negative curvature

Qian Peng and Peiwei Wu  
December 27, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Main result

Fix a smooth closed Riemannian manifold of strictly negative sectional curvature in dimension $d\ge 2$. For normalized quasimodes with $\|(-h^2\Delta_g-1)u_h\|_2=o(h/\log(1/h))$, Theorem 1 gives

$$
h_{\mathrm{KS}}(\mu,g^1)\ge \frac{1}{2}D_\mu,\qquad
D_\mu=\int_{S^*M}\log|\det(Dg^1_x|_{E^u_x})|\,d\mu(x).
$$

Here $g^t$ is the unit-speed geodesic flow and all logarithms are natural. This proves the inequality proposed in [Anantharaman–Koch–Nonnenmacher (2.6)](https://arxiv.org/pdf/0704.1564#page=5) under strict negative sectional curvature. It applies to eigenfunctions and to limits that may be nonergodic. The inequality concerns the total entropy. It makes no assertion that a prescribed invariant mixture occurs or that each component separately satisfies the inequality.

## Which bound improves?

Write $b$ for the maximal uniform exponential growth rate of the derivative of the flow. The difference between the new lower bound and the AKN expression $D_\mu-(d-1)b/2$ is $((d-1)b-D_\mu)/2$.

| Closed quotient, minimum curvature $-4$ | AKN | Half-Ruelle | Difference |
| --- | ---: | ---: | ---: |
| Complex hyperbolic, complex dimension $\ell\ge2$ | $1$ | $\ell$ | $\ell-1$ |
| Quaternionic hyperbolic, quaternionic dimension $\ell\ge2$ | $3$ | $2\ell+1$ | $2\ell-2$ |
| Cayley hyperbolic plane | $7$ | $11$ | $4$ |

Corollary 2 gives these differences exactly. Theorem 3 gives a locally uniform positive gain over AKN on a $C^2$-open dense family among smooth negatively curved metrics on each closed connected manifold admitting such a metric in dimension at least three. The gain can vary with the neighborhood. The metric stays fixed in each semiclassical limit.

A strict gap above half in general variable curvature, general Anosov geodesic flows beyond strict negative curvature, positive fixed logarithmic widths and quantum unique ergodicity remain outside these results.

## Reading the proof

- Sections 2–3 derive a mean inequality from a single insertion in a weighted operator product. Entropy of finite orbit names then gives the bound for the full measure.
- Section 4 proves the form of [Wu and Peng, Proposition 3.1, (3)](https://doi.org/10.5281/zenodo.25673796) needed here. Equation (12a) keeps the transport weights on the same ray. The weaker prefactor suffices because the logarithmic time multiplier is arbitrary. The [earlier hyperbolic residual estimates](https://doi.org/10.5281/zenodo.25673162) give related component and spectral concentration bounds.
- Section 5 uses the one-sided matrix inequality (17a) and a Jacobi index form to compare unstable expansion as the deformation shrinks to a periodic orbit.
- Sections 6–7 compare the [strict real hyperbolic gap of Peng and Wu](https://doi.org/10.5281/zenodo.25677509) in every fixed dimension at least three with equality in a symbolic model.

## Reproduction

From this directory, use a current TeX Live installation and Python 3 with its standard library.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
python3 -I -B verify.py
~~~

The bibliography is in the source. The Python program is self-contained. It runs 57,092 exact finite checks in 51 groups. The signed four-state example compares an enumeration of words through length eight with derivatives of a matrix power. The real-tilt norm check uses a single input vector. Other tests cover finite partitions, logarithmic time arithmetic, curvature inequalities, rank-one multiplicities and a discrete index form. The Walsh checks compute all words of lengths one through six on registers of one to three digits.

These diagnostics do not certify the entropy theorems, the analytic dispersion estimate or the limiting metric argument. The proofs are analytic.

## Lean 4 formalization (`v1.0.1`)

The companion Lean 4 archive (`lean4_L272_v101.tar.gz`, attached to release `v1.0.1` and archived on Zenodo, with core sources also in `lean4/`) formalizes the fixed-operator Hilbert-space interpolation, ordered-history score, and Kolmogorov–Sinai entropy transfer mechanism together with explicit converse examples (`50,064` declarations checked in `nanoda_bin`, `0` errors, standard axioms only). As documented in `lean4/SCOPE.md`, the geometric flow construction, microlocal dispersion estimates, metric deformation, and full Theorems 1 and 3 remain analytic.
