<h1 align="center">The last swing of an aging pendulum</h1>

<p align="center">
  <i>A spring or pendulum whose stiffness fades swings ever more slowly, until it swings for the last time. This project is about that moment.</i>
</p>

<p align="center">
  <a href="paper/last-swing.pdf"><b>Read&nbsp;the&nbsp;paper&nbsp;(PDF)</b></a>
  &nbsp;·&nbsp; <a href="#main-results">Main&nbsp;results</a>
  &nbsp;·&nbsp; <a href="lean/AgingSpring.lean">Lean&nbsp;proof</a>
  &nbsp;·&nbsp; <a href="#reproduce-it">Reproduce&nbsp;it</a>
  &nbsp;·&nbsp; <a href="#caveats">Caveats</a>
</p>

<p align="center">
  <a href="https://github.com/ehsanmok/aging-spring/actions/workflows/lean.yml"><img alt="Lean proof" src="https://github.com/ehsanmok/aging-spring/actions/workflows/lean.yml/badge.svg?branch=main"></a>
  <a href="https://github.com/ehsanmok/aging-spring/actions/workflows/python.yml"><img alt="Python checks" src="https://github.com/ehsanmok/aging-spring/actions/workflows/python.yml/badge.svg?branch=main"></a>
</p>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/hero-dark.png">
  <img src="docs/img/hero-light.png" width="100%" alt="Angle against time for a pendulum launched with the same action at 60 different phases. It oscillates, swings for the last time, and then the motions fan out into free flight. Two of them come to rest.">
</picture>

<p align="center"><sub>One aging pendulum, launched with the same action at 60 different phases. After the last swing every launch keeps its own spin forever. Two launches come to rest.</sub></p>

## The question

Steven Strogatz [asked](https://x.com/stevenstrogatz/status/2136292605516513556) for a renormalization analysis of the aging springs $`x''+e^{-\varepsilon t^p}x=0`$ of [Krisner and Troy](https://doi.org/10.3934/dcds.2025102): find all the time scales, and explore the transitions between them analytically. The paper does this for springs, $`f(x)=x`$, and pendulums, $`f(x)=\sin x`$, with a general fading stiffness $`k(t)`$:

```math
x''+k(t)\,f(x)=0 .
```

## The idea

Measure time by the **phase still to come**, $`z(t)=\int_t\omega\,dt'`$ with $`\omega=\sqrt{k}`$. With $`s=\ln z`$, the equation becomes, exactly,

```math
\boxed{\;x_{ss}+2\nu(s)\,x_s+e^{2s}f(x)=0\;}
```

```math
2\nu=\frac{d}{dt}\Bigl(\frac{z}{\omega}\Bigr)
```

This **running index** $`\nu`$ carries everything that the last swing can know about the aging law. All results below concern one number, the **terminal velocity** $`v_\infty`$ with which the oscillator drifts away once its stiffness is gone.

## Main results

### A. There are three ways to die

The running index is the von Mises function of **extreme value theory**. If $`2\nu\to\xi`$, the last swing of a slowly aging oscillator depends only on $`\xi`$, that is, on whether the law is of Fréchet type $`(\xi>0)`$, Gumbel type $`(\xi=0)`$ or Weibull type $`(\xi<0)`$. A spring that comes to rest ends its life as a Bessel function of half the index,

```math
z^{-\xi/2}\,J_{\xi/2}(z),
```

so it crosses zero for the last time when $`j_{\xi/2,1}`$ radians of phase are left. Every law $`e^{-\varepsilon t^p}`$ is of Gumbel type.

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/classes-dark.png">
  <img src="docs/img/classes-light.png" width="620" alt="The motion that comes to rest, against the phase still to come, for power-law aging, exponential aging and finite life. The last zeros are at pi, 2.40 and 1.87.">
</picture>
</p>

### B. The law of the last swing

The Gumbel class is the only one in which the last swing of a pendulum is integrable: it is a third **Painlevé** transcendent. Let $`\omega_*`$ be the frequency at the moment when one radian of phase is left. A slowly aging pendulum of this class with action $`J=8j\,\omega_*`$ ends with

```math
\sinh^2\frac{\pi v_\infty}{4\,\omega_*}=\bigl(e^{2\pi j}-1\bigr)\sin^2\Theta ,
```

where $`\Theta`$ is the launch phase up to a shift. For exponential aging this is exact, with action and phase taken in the distant past. In general the error vanishes as the aging becomes slower. For a random launch phase it follows that

```math
P\bigl(|v_\infty|\le x\,\omega_*\bigr)\to\frac{2}{\pi}\arcsin\frac{\sinh(\pi x/4)}{\sqrt{e^{2\pi j}-1}} .
```

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/law-dark.png">
  <img src="docs/img/law-light.png" width="620" alt="Terminal spin against launch phase for three actions. Simulated pendulums, shown as circles, lie on the predicted curves.">
</picture>
<br><sub>Lines: the formula. Circles: simulated pendulums. No constant is fitted.</sub>
</p>

### C. The geometry of coming to rest

For $`k=e^{-\varepsilon t}`$, the pendulums that come to rest are those that trace **Amsler's surfaces**, the surfaces of curvature $`-1`$ that contain two straight lines. Such a pendulum stops at an angle with $`|\cos(\theta_\infty/2)|=e^{-\pi j}`$. Every surface carries two of them, one on the blue part and one on the orange part, and

```math
e^{-2\pi j_1}+e^{-2\pi j_2}=1 .
```

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/surface-dark.png">
  <img src="docs/img/surface-light.png" width="430" alt="Amsler's surface with its two straight lines.">
</picture>
</p>

### D. A law that cannot be written

The terminal velocity is a smooth conserved quantity of the spring and of the pendulum. Yet, for all $`p,\varepsilon>0`$:

- $`x''+e^{-\varepsilon t^p}x=0`$ has **no nonzero solution in closed form**, and its differential Galois group is $`\mathrm{SL}_2(\mathbb C)`$;
- no nonconstant conserved quantity, of the spring or the pendulum, can be written as a rational function of the state with closed-form coefficients in time;
- for $`p=1`$ and algebraic $`\varepsilon,x_0,v_0`$ (not $`x_0=v_0=0`$), the terminal velocity of the spring is a **transcendental number**. So such a spring never comes to rest.

The theorem behind the first point is **verified in Lean 4**.

### E. Chaos by repair

Aging alone is orderly: every motion ends in free flight. Now restore the stiffness from time to time.

- A spring repaired at random (Poisson) times has a **positive Lyapunov exponent**, unless it does not age at all.
- A pendulum repaired with period $`\tau`$ has **positive topological entropy** for all $`\tau`$ outside a discrete set. For large $`\tau`$, every sequence of integers up to $`c\tau`$ occurs as its net turns between repairs. The digits of $`\pi`$, for example:

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/pi-dark.png">
  <img src="docs/img/pi-light.png" width="620" alt="Net turns of a repaired pendulum against the number of repairs. The turns between successive repairs are 3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8.">
</picture>
<br><sub>One pendulum with stiffness e<sup>−t</sup>, released from rest and repaired every 60 units of time.</sub>
</p>

## The time scales

For $`x''+e^{-\varepsilon t^p}x=0`$ with $`\varepsilon\ll1`$:

| Scale | Size | What happens |
|:--|:--|:--|
| Period | $`1`$ | ordinary oscillation |
| Phase slip | $`\varepsilon^{-1/(p+1)}`$ | naive perturbation theory fails |
| Aging | $`\varepsilon^{-1/p}`$ | the stiffness falls by a factor $`e`$ |
| Freeze-out $`t_*`$ | $`\bigl(\tfrac{2}{p\varepsilon}\ln\tfrac1\varepsilon\bigr)^{1/p}`$ | one radian of phase is left |
| Last swing | $`t_*/\ln\tfrac1\varepsilon`$ | the Bessel crossover |
| Free flight | beyond | $`x\approx x_\infty+v_\infty t`$ |

The index runs as $`\dfrac{d\nu}{ds}\simeq-\dfrac{2p}{p-1}\nu^2`$: the exponent $`p`$ is marginally irrelevant, and every law flows to $`p=1`$, but only logarithmically.

## How it is checked

All proofs are written out in the [paper](paper/last-swing.pdf). In addition:

- **Lean 4 with Mathlib** verifies the theorem on closed forms (D), the exact equation, the identity that singles out the Gumbel class (B), the formula for $`v_\infty`$ of a spring, and the Lie algebra step for random repairs (E). The workflow fails if one of these statements uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- **Numerical tests** cover seven aging laws and eleven pairs $`(p,\varepsilon)`$ for A, four laws and three actions for B, three surfaces for C, and Lyapunov exponents and 25 digits of $`\pi`$ for E.
- **Quoted theorems.** B and C use Novokshenov's connection formula for Painlevé III. The transcendence in D uses Siegel's theorem. E uses theorems of Furstenberg, Conley and Moser, and Burns and Weiss.

## Reproduce it

**Numbers and figures** (Python 3.13, a few minutes):

```sh
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
make check     # test every prediction
make figures   # redraw all figures
```

**Formal proof** (needs [elan](https://github.com/leanprover/elan), downloads several GB of prebuilt Mathlib):

```sh
make lean
```

**Paper** (needs TeX Live with `latexmk`):

```sh
make paper
```

**Where things are**

- [`paper/`](paper): the paper as [PDF](paper/last-swing.pdf), with its LaTeX source and figures
- [`lean/AgingSpring.lean`](lean/AgingSpring.lean): the formal proof, pinned to Lean and Mathlib v4.37.1
- [`scripts/`](scripts): [`verify_algebra.py`](scripts/verify_algebra.py) checks the identities in the proofs. [`crossover_table.py`](scripts/crossover_table.py) and [`three_classes.py`](scripts/three_classes.py) test A, [`last_swing.py`](scripts/last_swing.py) tests B and C, [`chaos.py`](scripts/chaos.py) tests E.
- [`results/`](results): the numbers that these scripts write

## Caveats

- **Not reviewed.** The mathematics, programs and text were produced with Claude (Anthropic) at the author's request. Apart from the statements verified in Lean, nobody has checked the proofs independently.
- **Novelty is not established.** Only a limited literature search was done. Freeze-out, the leading Bessel profile and last-crossing thresholds were found [earlier](https://github.com/long-mathematics/aging-oscillators) [by others](https://github.com/bolverk/aging-spring-renormalisation), the case $`p=1`$ is classical, and chaos in pendulums with periodically varying coefficients is known. The paper's introduction says what was found where.
- **Lean covers part of the paper.** It does not cover the limits, the probability law, the geometry, the Galois groups or the chaos theorems, nor the short argument that $`e^{-\varepsilon t^p/2}`$ is transcendental (Corollary 6.2).
- **No licence** has been chosen yet, so the usual copyright applies.

## Cite

```bibtex
@misc{kermani2026lastswing,
  author = {Ehsan M. Kermani},
  title  = {The last swing of an aging pendulum},
  year   = {2026},
  url    = {https://github.com/ehsanmok/aging-spring}
}
```
