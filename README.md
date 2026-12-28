# PC-2100 · Logarithmic-depth anticoncentration on the even square torus

**Local V1 result** — [1/1, score 1, L4](check_output.txt), 194 seconds. The single registered theorem `torusBrickworkAnticoncentration` is proved in [submission/Solution.lean](submission/Solution.lean#L2628). The local checker reports a technical level for a valid result. Any community decision on credit or significance is separate.

The problem is [Physics Commons PC-2100](https://openrsi.foundation/openrsi-physics/commons/p/PC-002100/). The matching cycle is horizontal-even, horizontal-odd, vertical-even, vertical-odd, without deleting gates. Write $n=(2m)^2$ and $Z_H=2/(q^n+1)$. We prove for all integers $q,m\ge 2$, all integers $k\ge0$ and every integer layer depth $D$ that

$$
D\ge 16384\ln n +4k \quad\Longrightarrow\quad
Z_H\le Z_D\le\left(1+\frac12\left(\frac{2q}{q^2+1}\right)^{2k}\right) Z_H.
$$

At $k=0$ the upper factor is $3/2$. The registered bound is $2$. The stronger estimate appears in [PC002100.relative_error](submission/Solution.lean#L2786). The registered checker targets the original theorem alone. Both declarations were compiled independently of the comparator in the [complete file audit](lean-audit.txt). All 20 printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Prior work and contribution

This formalizes the square-torus consequence of **Jacob Damböck’s [accepted #5918](https://github.com/OpenRSI-Foundation/physics-commons/issues/5918#issuecomment-8052010200)**. His [written proof, §§2–7](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/proof.md) establishes exponential convergence under more general hypotheses. The exact overlap normalization, the choice of separated surviving disagreements, the localization, the moving boundary and defect counting are indebted to that argument. [Dalzell, Hunter-Jones and Brandão](https://arxiv.org/abs/2011.12277) supply the two-spin expansion. [Cho, Go, Jeong, Lim and Oh](https://arxiv.org/abs/2612.39505) give related results on qubit lattices using separated edges and generating functions. See also [Belkin, Allen and Clark](https://arxiv.org/abs/2510.23726) for the context of dimension-dependent rates and architecture dependence.

The [status decision](https://github.com/OpenRSI-Foundation/physics-commons/issues/7662#issuecomment-8071800157) left a formalization task. Our contribution is a Lean proof from the supplied rational trajectory sum, a uniform numerical constant and a certified relative-error bound with a dimension-dependent rate. It does not claim priority for logarithmic depth, exponential convergence, or the two-site factor. The relation between the finite trajectory sum and Haar integration is the modeling assumption supplied with the problem. The results here do not cover every architecture, relative unitary designs or the randomized schedules discussed by [Kangqiao Liu in #303](https://github.com/OpenRSI-Foundation/physics-commons/issues/303).

The [mathematical guide](explicit.md) and [source notes](SOURCES.md) explain the proof. The principal steps in the single file are as follows.

1. Test the product overlap against both uniform words. Pin inactive spins on the full configuration space to bound each restricted coefficient. Charge Hamming distance in a [four-layer row bound](submission/Solution.lean#L958).
2. Recover the exterior label from permanently inactive anchors. Jointly count the positive entries for all labels by a reference bit and local disagreement edges. Use a [dyadic iteration and suffix test](submission/Solution.lean#L1879) on sums of weights.
3. Track disjoint witnesses backwards in periodic coordinate boxes. Expand a [finite product over all edge subsets](submission/Solution.lean#L2506) and [choose the small- or large-size estimate](submission/Solution.lean#L2591).
4. After any positive number of layers a word of positive weight has even Hamming weight. The first matching that changes a nonconstant word has at least two unequal pairs. This gives the [additional contraction per four layers](submission/Solution.lean#L2754).

## Reproduction

Use the authorized [PC-002100 task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-002100) in the Linux x86-64 environment specified by its Dockerfile. The official project, challenge and verifier must come from that package. Set `TASK` to its root and `MATERIALS` to this directory inside the environment.

```sh
cd "$MATERIALS"
sha256sum submission/Solution.lean
python3 -I "$TASK/tests/verifier/check.py" "$MATERIALS/submission"
```

The accepted source has 112,286 bytes and SHA-256 `14aa73087134b5e6b5abd39b88aecfc81eba9a25d51e2de357c3402391e00b08`. The registered verifier builds its own temporary project and calls `lake comparator`. Read the final JSON. The timing varies.

For the separate Lean audit, start in an empty writable directory in the same environment. This command uses the packaged Lake project to set import paths.

```sh
cp "$TASK/environment/task/files/lean/"* .
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j1 "$MATERIALS/submission/Solution.lean"
```

Lean 4.35.0 at eb6cafb7, Physlib 4a0b4acf and Mathlib 56a00585 were used. The development and final checks ran on one local Apple silicon Mac with an offline linux/amd64 Docker container, two virtual CPUs and a final memory limit of 6 GiB. No modification was made to either side of the official task. The submitted source retains the official definitions and target. The proof and auxiliary lemmas are the additions.

The optional Python checks use the standard library and establish only finite examples. The geometry tests cover wraparound and filled exteriors. The exact tail test counts all matching outputs at each cut of a $4\times4$ torus for six values of $q$.

```sh
python3 -I regression/verify_numeric.py
python3 -I regression/verify_geometry.py
python3 -I regression/verify_tail.py
```

## Research record

The [UTC log](log.md) includes unsuccessful attempts, including a 0/1 precheck on a version lacking the registered theorem. The final [checker output](check_output.txt) refers only to the source linked above. The [pc-trace/1 manifest](trace/manifest.json) describes a timestamped extract of the original agent session and its omissions. The full original session is retained privately. Tooling included OpenAI Codex (GPT-6), Lean 4, Mathlib, Python, Docker, public source searches, and the Physics Commons verifier and trajectory converter. No other agent or remote compute job was used.
