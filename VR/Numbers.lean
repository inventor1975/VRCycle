-- VR-Numbers (DOI 10.5281/zenodo.20272025, all versions)
-- Operational superstructures: ℤ, ℚ, ℝ, ℂ over VR natural numbers.
-- Linear import chain reflects depths of operationality (§VI.4):
-- each level is built strictly over the previous one.
import VR.Numbers.Integers
import VR.Numbers.IntegersOp
import VR.Numbers.IntegersOrd
import VR.Numbers.RationalsOp
import VR.Numbers.RealsOp
import VR.Numbers.Division   -- 2026-11-24: Euclidean division, divisibility, factorial, binomial — no convention value
import VR.Numbers.RealsComplete   -- 2026-12-16: Cauchy completeness (moduli in hand)
import VR.Numbers.ComplexOp     -- 2026-12-16: ℂ over the operational reals
import VR.Numbers.RealsOmniscience   -- 2026-12-16: zero test = WLPO, sign test = LPO
import VR.Numbers.RealsUncountable   -- 2026-12-16: the reals are not enumerable (rules in hand)
import VR.Numbers.RealsIVT   -- 2026-12-16: IVT for every uniformly continuous act
import VR.Numbers.RealsMax   -- 2026-12-16: the maximum of every uniformly continuous act
import VR.Numbers.RealsAttain   -- 2026-12-18: attaining the maximum (f(c) = S) costs LLPO
import VR.Numbers.RealsIntegral   -- 2026-12-16: the integral of every uniformly continuous act
import VR.Numbers.RealsIntegralLaws   -- 2026-12-16: the integral's laws
import VR.Numbers.RealsIntegralUpTo   -- 2026-12-16: the integral over [0,x]
import VR.Numbers.RealsFTC   -- 2026-12-16: the fundamental theorem of calculus
import VR.Numbers.RealsNewtonLeibniz   -- 2026-12-16: Newton–Leibniz
import VR.Numbers.RealsBrouwer          -- 2026-12-16: Brouwer on [0,1]
import VR.Numbers.RealsBetween           -- 2026-12-17: the integral over [a,b] as a real
import VR.Numbers.RealsDeriv             -- 2026-12-17: derivative rules (sum, neg, linear, increment)
import VR.Numbers.RealsNLUpTo            -- 2026-12-17: Newton–Leibniz on [0,x], [a,b]; g' = 0 ⇒ constant
import VR.Numbers.RealsArch               -- 2026-12-17: Archimedes for VR rationals; rofQ faithful; g' = 0 ⇒ g x = g 0 in ℚ
import VR.Numbers.RealsProduct            -- 2026-12-17: product rule (g·h)' = f·h + g·f₂ as HasDeriv; antiderivatives bounded
import VR.Numbers.RealsChain              -- 2026-12-17: chain rule (h∘g)' = Q.f∘g · P.f as HasDeriv; g Lipschitz
import VR.Numbers.RealsMetric             -- 2026-12-17: metric spaces (Bishop) on []: |q|, |x| for reals; ℚ and ℝ_VR metrics
import VR.Numbers.RealsMetricLim          -- 2026-12-17: subspaces, limits, completeness of ℝ_VR (moduli as data), uniform continuity
import VR.Numbers.RealsBanach             -- 2026-12-17: reals with modulus as data (RMod), completeness, Banach (contraction by ½)
import VR.Numbers.RealsMetricProd         -- 2026-12-17: max of reals, product spaces, Lipschitz maps (⇒ UC, compositions)
import VR.Numbers.RealsBanachGen          -- 2026-12-17: Banach with a general constant (c^p + c^p ≤ 1, p as data)
import VR.Numbers.RealsBanachLt           -- 2026-12-17: Bernoulli; p = 2^m from c ≤ 1 − ε_m; Banach for every witnessed c < 1
import VR.Numbers.RealsMetricBalls        -- 2026-12-17: the ball formal topology of a metric space (Vickers), bridge to Topology
import VR.Numbers.RealsMetricCont         -- 2026-12-17: a UC map is a continuous map of ball topologies (5b)
import VR.Numbers.RealsMetricPoints       -- 2026-12-17: formal points; every point is one; the ball topology is non-degenerate
import VR.Numbers.RealsIntegralSmul         -- 2026-12-18: c·F as an act (|c| ≤ 2^B as data); ∫(c·F) ≈ c·∫F on [0,1], [0,x], [a,b]
import VR.Numbers.RealsProductUC           -- 2026-12-18: product of bounded acts; ofDeriv; f·h + g·f₂ as an act; integration by parts
import VR.Numbers.RealsUpToR               -- 2026-12-18: the integral up to a REAL endpoint (diagonal; respects rEq); ∫ₐᵇ for real a, b
import VR.Numbers.RealsNLUpToR             -- 2026-12-18: Newton–Leibniz at REAL points (g on a real; ∫₀ˣ ≈ g x − g 0; ∫ₐᵇ ≈ g b − g a)
import VR.Numbers.RealsBits                 -- 2026-12-18: bounds 2^B FOUND (ibits, qbits, ucfC); c·F and F·G with nothing supplied
import VR.Numbers.Sperner                  -- 2026-12-19: Sperner on the square grid by parity; the triangle FOUND by search (Brouwer 2D, S1)
import VR.Numbers.Sperner3                 -- 2026-12-19: Sperner on the cube grid by parity (Kuhn tetrahedra); the tetrahedron FOUND by search (Brouwer 3D, S1)
import VR.Numbers.RealsBrouwer2            -- 2026-12-19: Brouwer on the SQUARE, approximately: afp k computed, moved by ≤ ε_k (S2)
import VR.Numbers.RealsBrouwer3            -- 2026-12-19: Brouwer on the CUBE, approximately: afp3 COMPUTED by 3D Sperner (S2)
import VR.Numbers.SpernerN                 -- 2026-12-19: Sperner in every dimension n by parity (prism grid); the cell FOUND by search (nD Brouwer, N1–N2)
import VR.Numbers.RealsBrouwerN            -- 2026-12-19: Brouwer on the n-CUBE, every n, approximately: afpN COMPUTED by SpernerN (N3)
import VR.Numbers.RealsFix2                -- 2026-12-19: the EXACT fixed point on the square costs LLPO (llpo_of_fix2)
