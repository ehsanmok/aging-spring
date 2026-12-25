# The aging spring, renormalized

The problem is Strogatz'''s challenge on the Krisner''“Troy equation: find every time scale and explore the transitions analytically.

```math
x'' + e^{-\varepsilon t^{p}}\,x = 0,\qquad 0<\varepsilon\ll 1,\; p>0
```

**The answer in three lines**

- Measured by the phase still to come, every aging spring is a Bessel equation whose index drifts slowly to 0. The exponential spring (p = 1) is the fixed point.
- One number, the index at freeze-out, gives the last crossing, the resonances and the terminal velocity.
- No p > 0 has a closed-form solution. The differential Galois group is the full SL'‚‚.

**Status.** The proofs below are complete on paper. Their algebraic identities pass exact computer-algebra checks (discriminant identities up to degree 5, the positivity recursion up to degree 59). The accompanying Lean file has not been compiled, so nothing here is Lean-verified yet.

## 1. The renormalized equation

Let Ï‰ = e^('ˆ’Îµtáµ–/2) be the frequency. Use as clock the phase still to come, z, and its logarithm s = ln z.

```math
z(t)=\int_t^\infty \omega\,dt',\qquad 2\nu(s)=\frac{d}{ds}\ln\frac{\omega}{z}
```

**Theorem 1.** For any positive, integrable frequency Ï‰, exactly:

```math
x_{ss}+2\nu(s)\,x_s+e^{2s}x=0
```

*Proof.* Since dz/dt = 'ˆ’Ï‰, d/dt = 'ˆ’(Ï‰/z) d/ds. So x'''''' = (Ï‰/z) d/ds\[(Ï‰/z) x\_s\] = (Ï‰/z)Â² \[x\_ss + 2Î½ x\_s\]. Also Ï‰Â² = (Ï‰/z)Â² zÂ². Add and divide by (Ï‰/z)Â². 'ˆŽ

If Î½ is constant, the solutions are z^('ˆ’Î½) J\_Î½(z) and its partner. So Î½ is a **running Bessel index**: all memory of how the spring ages sits in this one function.

**Theorem 2 (exact flow).** For k = e^('ˆ’Îµtáµ–), p '‰  1, put a = 1 + 2Î½ and Î· = (p'ˆ’1)/(pÎµtáµ–). Then

```math
\frac{da}{ds}=a\,(1-a-2a\eta),\qquad \frac{d\eta}{ds}=\frac{2p}{p-1}\,a\,\eta^{2}
```

*Proof.* With Ï† = Îµtáµ–, a = zÏ†'/(2Ï‰) and Î· = Ï†''''/Ï†'Â². Differentiate, using z''' = 'ˆ’Ï‰, Ï‰' = 'ˆ’Ï†'Ï‰/2 and d/ds = 'ˆ’(z/Ï‰) d/dt. 'ˆŽ

Time runs toward s '†’ 'ˆ’'ˆž. There Î· '†’ 0, a stays slaved to 1/(1+2Î·), and Î½ = 'ˆ’Î· + O(Î·Â²). Hence

```math
\frac{d\nu}{ds}\simeq-\frac{2p}{p-1}\,\nu^{2}
```

The index dies only like 1/s. The exponent p is **marginally irrelevant**: every p ends up behaving like p = 1, but logarithmically slowly.

Power-law springs k = (1 + t/Z)^('ˆ’Î±), Î± > 2, are also fixed points, with constant Î½ = 1/(Î± 'ˆ’ 2).

## 2. The time scales

| Scale | Size | What happens |
| --- | --- | --- |
| Period | 1 | Ordinary oscillation |
| Phase slip | Îµ^('ˆ’1/(p+1)) | Naive perturbation theory fails; WKB still works |
| Aging | Îµ^('ˆ’1/p) | Stiffness falls by e; amplitude grows as e^(Îµtáµ–/4) |
| Freeze-out T | (2 ln(1/Îµ)/(pÎµ))^(1/p) at leading order | One radian of phase left (z = 1); oscillation ends |
| Crossover width Î” | 2/(pÎµT^(p'ˆ’1)) | Duration of the last swing; Î”/T \~ 1/ln(1/Îµ) |
| Ballistic | t 'ˆ’ T '‰« Î” | Free flight, x '‰ˆ a + v'ˆžt |

Freeze-out is defined by z(T) = 1. For small Îµ, Ï†\_T = ÎµTáµ– satisfies

```math
\varphi_T = \tfrac{2}{p}\ln\tfrac1\varepsilon+2\ln\tfrac2p-\tfrac{2(p-1)}{p}\ln\varphi_T+o(1)
```

The total phase is finite, so there are finitely many oscillations, about Î¦/Ï' zeros:

```math
\Phi=\Gamma\!\left(1+\tfrac1p\right)\left(\tfrac{2}{\varepsilon}\right)^{1/p}
```

## 3. What happens at freeze-out

Let Î½\* be the index at z = 1. To leading order Î½\* '‰ˆ (1 'ˆ’ p)/(2 ln(1/Îµ)). Let B be the bounded motion, normalized so that B '†’ 1.

**Theorem 3 (crossover law).** For z in any fixed range (0, Z\],

```math
B=2^{\nu_*}\Gamma(1+\nu_*)\,z^{-\nu_*}J_{\nu_*}(z)+O(\nu_*^2)
```

So the last crossing of the bounded motion is at z = j(Î½\*,1) + O(Î½\*Â²), where j(Î½,1) is the first positive zero of J\_Î½. For p = 1 this is exact, with j(0,1) = 2.4048.

*Proof.* Put m = Ï‰/z, so m_s = 2Î½m and (m B_s)_s = 'ˆ’m zÂ²B. Integrating from s = 'ˆ’'ˆž, where B = 1, gives a Volterra equation. Its kernel depends on Î½ only through m(s'')/m(s') = exp('ˆ’'ˆ«2Î½), taken from s'' to s'. By Theorem 2, Î½(s) differs from Î½\* by at most C Î½\*Â² (1+\|s\|) as long as \|s\| is much smaller than 1/\|Î½\*\|. The weight e^(2s'') makes earlier s negligible. The kernel therefore differs from the constant-index one by at most C Î½\*Â² (1+sÂ²) times that weight, and Gronwall's inequality gives the claim. The constant-index solution tending to 1 is the Bessel expression shown. 'ˆŽ

**Theorem 4 (terminal velocity).** Exactly, for launch data x(0) = x'‚', x'(0) = v'‚':

```math
v_\infty = v_0\,B(0)-x_0\,B'(0)
```

and as Îµ '†’ 0, with Î¸ = Î¦ 'ˆ’ Ï'Î½\*/2 'ˆ’ Ï'/4,

```math
v_\infty=\sqrt{\tfrac{2\omega(T)}{\pi}}\;2^{\nu_*}\Gamma(1+\nu_*)\,\bigl(v_0\cos\theta-x_0\sin\theta\bigr)+\text{relative } O\!\left(\ln^{-2}\tfrac1\varepsilon\right)
```

(The error is measured against the prefactor.)

*Proof.* The Wronskian x'''B 'ˆ’ xB''' is constant. As t '†’ 'ˆž, B '†’ 1, x grows at most linearly and B''' decays faster than any power, so x''' tends to the constant'''s value at t = 0. That is the exact formula.

For the asymptotics write B = 'ˆš(z/Ï‰) V. Then V\_ss + (zÂ² 'ˆ’ Î½Â² 'ˆ’ Î½\_s)V = 0, and 'ˆšz V obeys an oscillator equation with perturbation (1/4 'ˆ’ Î½Â² 'ˆ’ Î½\_s)/zÂ². Compare it with index Î½\*, matching at z = Z by Theorem 3. Where Îµtáµ– '‰¥ 1, Î½Â² + Î½\_s = O(1/Ï†Â²), and Ï† is at least of order ln(1/Îµ) for z '‰¤ 'ˆšÎ¦; the integrated difference is O(ln'»Â²(1/Îµ)) there and O(Î¦^('ˆ’1/2)) beyond. Where Îµtáµ– '‰¤ 1 and t '‰¥ 1, the WKB error is O(Îµ^min(1,1/p)). On 0 '‰¤ t '‰¤ 1 the equation is x'''''' + x = O(Îµ). The large-z form of J\_Î½\* then gives the result. 'ˆŽ

**Resonance.** For a launch from equilibrium, v'ˆž vanishes and the spring comes to rest when

```math
\Phi(\varepsilon)=\left(n+\tfrac34\right)\pi+\tfrac{\pi}{2}\nu_*+O\!\left(\ln^{-2}\tfrac1\varepsilon\right)
```

The exponent p leaves its mark as a phase shift Ï'Î½\*/2 on top of the usual Ï'/4. For p = 1 and v'‚' = 1, x'‚' = 0 the exact result is v'ˆž = J'‚'(2/Îµ).

### Numerical check

The crossing column gives z at the last zero of the bounded motion, computed by high-accuracy integration.

| p | Îµ | Î½\* | Last crossing, computed | Predicted j(Î½\*,1) | Phase error, plain Bessel | Phase error, with Î½\* |
| --- | --- | --- | --- | --- | --- | --- |
| 0.5 | 0.02 | +0.0400 | 2.4666 | 2.4662 | 'ˆ’0.061 | +0.001 |
| 1 | 0.01 | 0 | 2.4048 | 2.4048 | 'ˆ’0.0004 | 'ˆ’0.0004 |
| 2 | 10'»'´ | 'ˆ’0.0523 | 2.3238 | 2.3237 | +0.086 | +0.004 |
| 3 | 10'»'µ | 'ˆ’0.0934 | 2.2605 | 2.2590 | +0.152 | +0.006 |

## 4. No closed form, for any p

''"Closed form''" means Liouvillian: reachable by algebraic functions, integrals and exponentials of integrals, in any finite nesting.

**Theorem 5.** Let F be an algebraically closed differential field of characteristic 0. Let u'''/u = b lie in F, with u transcendental over F. Work in an algebraically closed differential extension whose constants all lie in F. Then x'''''' + uÂ²x = 0 has no nonzero Liouvillian solution over F(u).

**Corollary.** For every p > 0 and Îµ > 0, the aging spring has no nonzero closed-form solution, even allowing arbitrary algebraic functions of t and táµ–. Over F(u) its differential Galois group is SL'‚‚. For any nonzero motion, x and x''' are algebraically independent over F(u), so no trajectory satisfies an algebraic relation between position, velocity, time and stiffness.

*Proof of the corollary.* Take u = e^('ˆ’Îµtáµ–/2) and F the algebraic closure of C(t, táµ–), so b = 'ˆ’(Îµp/2)t^(p'ˆ’1). If u were algebraic over C(t, táµ–), the norm of u would show that some power u'¿, n '‰¥ 1, lies in C(t, táµ–). Elements of that field behave like cÂ·t^Îº as t '†’ 'ˆž, but u'¿ decays faster than any power. So u is transcendental and Theorem 5 applies.

The group lies in SL'‚‚ because there is no x''' term. Every proper algebraic subgroup of SL'‚‚ has solvable identity component, which would give a Liouvillian solution. So the group is SL'‚‚. The orbit of a nonzero vector under SL'‚‚ has dimension 2, which gives the algebraic independence. 'ˆŽ

### Proof of Theorem 5

If x '‰  0 solves the equation, w = x'''/x solves the Riccati equation w''' + wÂ² = 'ˆ’uÂ². It is enough to show that no w algebraic over a Liouvillian tower does so.

**Step 1: recursion.** Let w be algebraic of degree N over a differential field K, with w''' + wÂ² = r in K and minimal polynomial Xá´º + e'‚Xá´º'»Â¹ + ''¦ + e\_N. Put e'‚' = 1. Applying the derivation shows the minimal polynomial divides its own image, which gives

```math
(j+1)\,e_{j+1}=e_1e_j-e_j'-r\,(N-j+1)\,e_{j-1},\qquad e_{N+1}=0
```

**Step 2: descent.** Suppose K = F(v), r lies in F, and v''' = vH(v) with H a polynomial. This covers an exponential (v = t) and an integral (v = 1/t). If e'‚ had a pole of order m at v = 0 with leading coefficient c, induction would give e\_j a pole of order mj with coefficient cÊ²/j!. Then e\_(N+1) '‰  0, a contradiction. So every e\_j is regular at v = 0, and evaluation there commutes with the derivation. The values satisfy the same recursion over F. They define a polynomial over F, and comparing multiplicities at any root a gives a''' + aÂ² = r. So a solution algebraic over F(v) produces one in F. Going down the tower one step at a time, it remains to exclude w algebraic over F(u) itself.

**Step 3: degree N '‰¥ 2.** Let g be the discriminant of the minimal polynomial. Conjugates satisfy (wáµ¢ 'ˆ’ w'±¼)''' = 'ˆ’(wáµ¢ + w'±¼)(wáµ¢ 'ˆ’ w'±¼), so

```math
\frac{g'}{g}=2(N-1)\,e_1
```

- *No zero at u = a '‰  0.* If g vanished there to order m, e'‚ would have a simple pole with positive residue Ï = m/(2(N'ˆ’1)) in units of Îº = ba 'ˆ’ a'''. Here Îº '‰  0, since otherwise a/u would be constant. The recursion multiplies the leading coefficient by (Ï + j)/(j + 1) > 0 each time, so e\_(N+1) '‰  0.
- *No zero at u = 0.* If g vanished there to order m '‰¥ 1, then e'‚ is regular, and so are all e\_j. Let c be the last nonzero value; the recursion gives c'''/c = e'‚(0). Combining this with g'''/g gives an element f '‰  0 of F with f'''/f = mb. Then f/uáµ is constant, so u is algebraic, a contradiction.
- *Infinity.* So g = p'‚'/S(u) with S monic of degree n and p'‚' in F. Let Î² be the value of e'‚ at u = 'ˆž. Expanding in 1/u, the even e\_j have leading coefficients that are positive rationals. The odd ones have leading coefficients XÎ² 'ˆ’ Yb, with X > 0 and Y > 0 rational for j '‰¥ 3. If N is odd, e\_(N+1) '‰  0 at once. If N is even, e\_(N+1) = 0 forces Î² = (Y/X)b, and then p'‚''''/p'‚' is a positive rational multiple of b. As before, u is algebraic, a contradiction.

**Step 4: degree N = 1.** Write w = P/S in lowest terms, with S of degree n. Reducing the Riccati equation modulo S shows w = S'''/S + A with A a polynomial in u, and

```math
S''+2AS'+(A'+A^2+u^2)\,S=0
```

Comparing degrees gives A = Î±u + Î² with Î±Â² = 'ˆ’1. The coefficient of u'¿'ºÂ¹ gives 2s\_n'''/s\_n = 'ˆ’(2n+1)b 'ˆ’ 2Î², where s\_n is the top coefficient of S. The lowest coefficient, at u^m with m '‰¤ n, gives f '‰  0 in F with f'''/f = 'ˆ’(mb + Î²). Hence

```math
\frac{\bigl((f/s_n)^2\bigr)'}{(f/s_n)^2}=\bigl(2(n-m)+1\bigr)\,b
```

The right side is a positive multiple of b, so u is again algebraic. Contradiction. 'ˆŽ

## 5. How the two pictures meet

- **The fixed points are where solvability is decided.** At constant index Î½ the equation is Bessel'''s, which has closed-form solutions exactly when Î½ is half an odd integer (a classical result). For power-law springs that means Î± = 2 + 2/(2n+1): 4, 8/3, 12/5, and so on.
- **Aging springs flow to Î½ = 0**, which is not on that list.
- **WKB is exact for a slightly different spring.** Damping by Îµ/2 gives x'''''' + (Îµ/2)x''' + e^('ˆ’Îµt)x = 0, solved exactly by cos and sin of (2/Îµ)e^('ˆ’Îµt/2). More generally, damping c is solvable exactly when c/Îµ is half an odd integer.

## 6. What was already known

- For p = 1 the equation is Bessel's equation of order 0, and the absence of closed-form solutions is classical.
- Freeze-out, the phase budget, the Bessel crossover at leading order and sharp last-crossing thresholds were worked out before this, including in the sources below.
- [arXiv 2606.07320](https://arxiv.org/pdf/2606.07320) gives a Galois criterion over C(s, e^(as)) with constant a. From an excerpt it appears to cover p = 1. The full paper has not been read here.
- The exact running-index equation, its flow, and a no-closed-form theorem for every p > 0 were not found in a short search. That is not a claim of priority.

Sources:

- [Krisner and Troy, New insights into the behavior of the classic aging spring problem](https://doi.org/10.3934/dcds.2025102)
- [aging-oscillators: Bessel profiles and last crossings](https://github.com/long-mathematics/aging-oscillators)
- [aging-spring-renormalisation: renormalization and a partial Lean formalization](https://github.com/bolverk/aging-spring-renormalisation)
- [Strogatz's post with the challenge](https://x.com/stevenstrogatz/status/2136292605516513556)

## 7. Finishing the Lean check

The Lean file states Theorem 5 and proves it by the steps above, along with Theorem 1, the exact part of Theorem 4 and the p = 1 damped spring. Theorems 2 and 3, the asymptotics in Theorem 4 and the corollary are not in it. It was written without a compiler, so some lemma names or tactics will probably need fixing. It counts as verified only when Lean accepts it and the final axiom listing shows nothing beyond Lean'''s three standard axioms.
