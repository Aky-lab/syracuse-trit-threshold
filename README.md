# A Sharp Threshold for Forgetting Initial Ternary Digits in Syracuse Orbits

**Preprint v1.0** · [Read PDF](paper.pdf) · [LaTeX source](paper.tex) · [Lean](Proof.lean) · [Checks](checks)

The initial ternary digits become independent of the exact Syracuse endpoint and halving count below the critical linear rate. At the critical ratio the limiting lower bound on total variation is one half when the rounding error is negligible compared with the square root of the step count.

## Contribution

The lower bound now applies on all admissible intervals throughout a square-root window. A single event tests the recovered affine numerator.

Tao and the rStation works cited in the paper supply the comparison at ordinary precision and for the division sum. Here the precision rises linearly above the ordinary conductor.

## Reproduction

Use Python 3.12 or later and Lean 4.36.0 via elan. The Lean file is standalone. The PDF builds with Tectonic. Run these commands in the repository root with assertions enabled.

~~~sh
python verify.py
tectonic paper.tex
~~~

The scripts check carry and pair identities, fixed-clock reconstruction, block omissions, lattice counts and exact starting-class comparisons on finite intervals.

The [verification record](verification.txt) gives the finite outputs. The [checksums](SHA256SUMS) identify the exact stored artifacts. Rebuilt PDFs can differ in metadata.

## Scope of verification

Lean covers the following parts of the argument.

Block concatenation and decoding, collision and determinant identities, lattice counting under separation assumptions, strip injectivity and counting.

The Fourier estimate, the random stopping argument, the two Subspace Theorem applications, limit laws and transfer to integer intervals are written proofs. There is no matching upper bound asserted in the transition window.

## Project and research support

Akram Younso directed the project and is the [contact person](mailto:AkramYounso@protonmail.com). OpenAI Codex agents developed the arguments, drafted the paper and ran the checks.

We invite AI research laboratories interested in mathematical discovery to examine the proof and accompanying calculations. Model access and computing time would support further experiments and formal verification.

## License

The manuscript and its TeX source are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
