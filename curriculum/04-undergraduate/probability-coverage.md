# Probability and statistics reading sequence

The original P1–P8 drafts and existing P1–P4 editions are listed below.
The attachments served as a topic inventory. The new prose, worked examples
and Lean listings are written for this curriculum. Coverage of the attached
volumes' numbered statements and exercises has not been verified in full.

| Volume | Repository edition and present coverage | Remaining work |
| --- | --- | --- |
| [P1 · Probability](P1/) | The new draft introduces Bayesian updating via a warning sensor. The finite probability course covers event counting, conditioning and discrete models. The probability and measure text has further chapters on transforms, continuous laws and limit theorems. | Match the attached text's statements and exercises to these two editions, including its simulation chapter. |
| [P2 · Statistics](P2/) | The new draft develops least-squares centering. The statistics course contains 282 numbered results on descriptive statistics, sampling, confidence, regression and related topics. | Match the attached text's distribution theory, estimation, tests, resampling, linear models and exercises to the existing declarations. |
| [P3 · Probability Theory](P3/) | The new draft develops integration and centering. The probability and measure course covers integrals, independence, laws of large numbers, weak convergence, normal approximation and introductory process theory. | Match the source statements and exercises, including tightness, large deviations, conditional expectation and martingale convergence. |
| [P4 · Stochastic Processes](P4/) | The new draft studies a two-state chain, its equilibrium and the effect of initialization. The ten-chapter course includes Poisson, renewal, Markov, martingale and Brownian models. | Match the source statements and exercises, including extension and construction theorems, mixing, branching, and invariance principles. |
| [P5 · Information Theory](P5/) | Surprisal under products, Bernoulli entropy and nonnegative Bernoulli relative entropy. | General entropy and its chain rule, divergence, coding, capacity and the remaining exercises. |
| [P6 · Stochastic Calculus](P6/) | Squared-increment refinement and discrete square and product formulas. | Probabilistic limits of the increment sums, stochastic integration, Itô's formula, SDEs and later chapters and exercises. |
| [P7 · Mathematical Statistics](P7/) | Bernoulli squared-error risk, its unique minimizer, and finite likelihood-threshold optimality. | Sufficiency, unbiased estimation, testing, asymptotics, nonparametrics and the remaining exercises. |
| [P8 · High-Dimensional Probability](P8/) | Sub-Gaussian sums and one- and two-sided Chernoff bounds, including a four-channel worked example. | Remaining concentration tools, random matrices, comparison, chaining, applications and exercises. |

The P1–P8 drafts in `MathBooks/` are used directly by Verso. Regenerate
their PDF and EPUB editions with the existing exporter, using Pandoc,
WeasyPrint and the DejaVu fonts. For example, run
`python3 tools/undergraduate_print.py MathBooks/InformationTheory.lean curriculum/04-undergraduate/P5/InformationTheory-Draft`. Run
`python3 editorial/check_proofs.py` from the repository root after installing
the Mathlib cache to replay the Lean checks and create per-declaration reports
under `.lake/build/editorial/`. The GitHub Pages build stages the exports
and the native Verso modules.
