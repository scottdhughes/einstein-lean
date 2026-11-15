import EinsteinFormal.Gravitationswellen1918.Defs41

/-!
# Statements: *Über Gravitationswellen* (1918), § 3, pp. 159–161, leg 41

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). § 3 "Die ebene Gravitationswelle": every display of pp. 159–161 up to the
heading of § 4, (14) (p. 159), (15), (16), (17), (18), (19) and the ds² row (p. 160), the γ array, (20) and (21) (p.
161), as printed, with the sentences between them quoted, in whole or in part, in the docstrings or below among what is
not formalized.

Readings, stated once (those of legs 39 and 40 hold for §§ 1–2):
* x₄ = it with calculus. In legs 39–40 Lean's fourth coordinate was a real stand-in for Einstein's x₄, and "x₄ = it"
  was used only as algebra over ℂ. § 3 differentiates "eine reelle Funktion von (x₁ + ix₄)", a function of x₁ − t.
  Here Lean's fourth coordinate is the real time t, Einstein's x₄ is it (`xE`), a field is complex-valued, and the
  paper's ∂/∂x₄ is (1/i) ∂/∂t (`pdx`); Σ_α ∂²/∂x_α² is then ∂₁² + ∂₂² + ∂₃² − ∂_t² (`Eq14` (iii)). (5), (6), (9) and
  (3) are taken over in this form (`div5x`, `box6x`, `t9x`, `prime3x`), the same expressions as in legs 39–40; their
  derivation from (2) and (8) is not redone in this convention (`Eq16` (iv) checks (8) with T = 0 for the waves).
* f and φ are real functions of one real variable, taken at x₁ + ix₄ = x₁ − t; f′, φ′ are their derivatives there.
  The α_μν and λ_ν are complex numbers; on the two "reelle" see `EqReal160`.
* The α_μν are symmetric where the count of the constants, (16) and (17) need it (γ′_μν = γ′_νμ).
* "Die λ_ν bedeuten vier … unendlich kleine Konstanten", "wenn man Größen zweiten Grades bezüglich der λ
  vernachlässigt": (19) is computed exactly with its term of the second degree in λ shown (`Eq19` (ii)–(iii)); the
  first-order part is the derivative at ε = 0 along ελ (`Eq19` (iv)), as in legs 39–40.
* The γ_μν of the new system: g_μν = −δ_μν + γ_μν as in (1), with g_μν from ds² = Σ g_μν dx_μ dx_ν; for (19),
  g = −JᵀJ with J_νμ = ∂x′_ν/∂x_μ. The arrays of p. 161 are γ_μν/φ′ and γ′_μν/φ′.
* "transportiert keine Energie", "der energiefreien Welle": every t_μσ of (9) is 0. For symmetric α with (15) and f′ ≠ 0
  this is α₂₂ = α₃₃, α₂₃ = 0 when α₂₂, α₃₃, α₂₃ are real (`EqSix160` (iii)–(iv)); over ℂ more α are energy-free
  (`EqSix160` (v)), and (17) and `Eq21` (iv) are about α₂₂ = α₃₃, α₂₃ = 0.
* Regularity, inline and at the point: f differentiable at x₁ − t for first derivatives, f C² there for (6) and for
  the derivatives of the t_μσ; φ differentiable at x₁ − t for (19).

Not formalized here: "Um deren physikalische Natur genauer zu durchschauen"; t_41/i as the density of the energy
current, t_44 as the negative energy density (the reading of p. 158, not formalized in leg 40 either; `Eq16` (ii) states
the values), and the momentum density of p. 161's last sentence (`flux_momentum_energy` gives its value); that (19) is a
change of coordinates (`det_jac19`, `jac19_singular` and `jac19_det_eventually` give the condition det J ≠ 0) and that
the new system's field is flat; "Dieser Umstand läßt sich darauf zurückführen, daß eine derartige Welle in gewissem
Sinne gar keine reale Existenz hat" and "ihre Existenz ist (in diesem Sinne) nur eine scheinbare" (interpretation;
`Eq21` (iv) states that every wave with α₂₂ = α₃₃ and α₂₃ = 0, the energy-free waves when α₂₂, α₃₃, α₂₃ are real and f′
is not 0 everywhere, comes from (19)); "Im eigentlichen Sinne real sind daher nur solche … Wellen" beyond the
decomposition of `EqTypes161` (i).
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)

/-- p. 159, (14), "Um die ebenen Gravitationswellen aufzufinden, machen wir den die Feldgleichungen (6) befriedigenden
Ansatz γ′_μν = α_μν f(x₁ + ix₄)": (i) for f differentiable at x₁ − t, ∂γ′_μν/∂x_λ = α_μν c_λ f′ with
c = (1, 0, 0, i) (so ∂/∂x₄ of f(x₁ + ix₄) is i f′); (ii) for f C² at x₁ − t, (6) holds there with T_μν = 0, for every
α; (iii) for F C² at the point, Σ_α ∂²F/∂x_α² with x₄ = it is ∂²F/∂x₁² + ∂²F/∂x₂² + ∂²F/∂x₃² − ∂²F/∂t². -/
def Eq14 : Prop :=
  (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
    ∀ μ ν l : Fin 4, pdx (fun z => wave14 α f z μ ν) l y = α μ ν * cw l * ((deriv f (y 0 - y 3) : ℝ) : ℂ))
  ∧ (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), ContDiffAt ℝ 2 f (y 0 - y 3) →
      ∀ μ ν : Fin 4, box6x (wave14 α f) μ ν y = 0)
  ∧ ∀ (F : Pt → ℂ) (y : Pt), ContDiffAt ℝ 2 F y →
      ∑ a, pdx (fun z => pdx F a z) a y
        = pdc (fun z => pdc F 0 z) 0 y + pdc (fun z => pdc F 1 z) 1 y + pdc (fun z => pdc F 2 z) 2 y
          - pdc (fun z => pdc F 3 z) 3 y

/-- p. 160, (15), "Die Gleichungen (5) liefern die Relationen α₁₁ + iα₁₄ = 0, α₂₁ + iα₂₄ = 0, α₃₁ + iα₃₄ = 0,
α₄₁ + iα₄₄ = 0. Sind die Bedingungen (15) erfüllt, so stellt (14) eine mögliche Gravitationswelle dar": (i) for f
differentiable at x₁ − t, the left side of (5) for (14) is (α_μ1 + iα_μ4) f′, so where f′ ≠ 0, (5) holds exactly when
(15) does; (ii) with (15) and f C² at x₁ − t, (14) satisfies (5) and (6) with T_μν = 0 there. -/
def Eq15 : Prop :=
  (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
    (∀ μ : Fin 4, div5x (wave14 α f) μ y = (α μ 0 + Complex.I * α μ 3) * ((deriv f (y 0 - y 3) : ℝ) : ℂ))
    ∧ (deriv f (y 0 - y 3) ≠ 0 →
        ((∀ μ : Fin 4, div5x (wave14 α f) μ y = 0) ↔ ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0)))
  ∧ ∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ), (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
      ∀ y : Pt, ContDiffAt ℝ 2 f (y 0 - y 3) →
        (∀ μ : Fin 4, div5x (wave14 α f) μ y = 0) ∧ ∀ μ ν : Fin 4, box6x (wave14 α f) μ ν y = 0

/-- pp. 160–161, (16), "Um deren physikalische Natur genauer zu durchschauen, berechnen wir deren Dichte des
Energiestromes t₄₁/i. Durch Einsetzen der in (15) gegebenen γ¹_μν in Gleichung (9) erhält man t₄₁/i = 1/4ϰ · f′² ·
[((α₂₂ − α₃₃)/2)² + α₂₃²]" (γ¹ as printed, for γ′; the γ′_μν are those of (14), subject to (15)), and p. 161, "Dichte
des Energiestromes, des Impulses und der Energie sind durch (16) gegeben": for κ ≠ 0, α symmetric with (15) and f
differentiable at x₁ − t, (i) t₄₁/i of (9) for (14) is 1/2ϰ · f′² · [((α₂₂ − α₃₃)/2)² + α₂₃²]; (ii) t_μσ = c_μ c_σ
t₄₁/i for all μ, σ (c = (1, 0, 0, i)), so t₁₁ = t₄₁/i = −t₄₄ and every t_μσ with an index 2 or 3 is 0; (iii) the value
printed in (16), with 1/4ϰ, holds exactly when f′² · [((α₂₂ − α₃₃)/2)² + α₂₃²] = 0; (iv) the t_μσ satisfy (8) with
T_μν = 0 where f is C² (with x₄ = it). (v) For α = `aProper 1 0` (α₂₂ = 1, α₃₃ = −1), f(s) = s and ϰ = 1: t₄₁/i = 1/2
everywhere, where (16) prints 1/4. -/
def Eq16 : Prop :=
  (∀ (κ : ℝ), κ ≠ 0 → ∀ (α : Matrix (Fin 4) (Fin 4) ℂ), αᵀ = α →
    (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) → ∀ (f : ℝ → ℝ) (y : Pt),
      (DifferentiableAt ℝ f (y 0 - y 3) →
        t9x (wave14 α f) κ 3 0 y / Complex.I = 1 / (2 * (κ : ℂ)) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α
        ∧ (∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = cw μ * cw σ * (t9x (wave14 α f) κ 3 0 y / Complex.I))
        ∧ (t9x (wave14 α f) κ 3 0 y / Complex.I = 1 / (4 * (κ : ℂ)) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α
            ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α = 0))
      ∧ (ContDiffAt ℝ 2 f (y 0 - y 3) → ∀ μ : Fin 4, ∑ σ, pdx (t9x (wave14 α f) κ μ σ) σ y = 0))
  ∧ ∀ y : Pt, t9x (wave14 (aProper 1 0) id) 1 3 0 y / Complex.I = 1 / 2

/-- p. 160, "Das Merkwürdige an diesem Resultat ist, daß von den sechs willkürlichen Konstanten, welche (bei
Berücksichtigung von (15)) in (14) auftreten, in (16) nur zwei auftreten. Eine Welle, für welche α₂₂ − α₃₃ und α₂₃
verschwinden, transportiert keine Energie": (i) for any six complex numbers there is exactly one symmetric α with (15)
having them as α₁₁, α₁₂, α₁₃, α₂₂, α₂₃, α₃₃; (ii) two symmetric α with (15) and the same α₂₂ − α₃₃ and α₂₃ give the
same t_μσ of (9) (ϰ ≠ 0, f differentiable at x₁ − t); (iii) α₂₂ − α₃₃ = 0 and α₂₃ = 0 give t_μσ = 0; (iv) for real
α₂₂, α₃₃, α₂₃ and f′ ≠ 0, t₄₁ = 0 forces α₂₂ − α₃₃ = 0 and α₂₃ = 0; (v) beyond the print, without that reality (iv)
fails: α = `aProper 1 i` (α₂₂ − α₃₃ = 2, α₂₃ = i) gives t_μσ = 0. -/
def EqSix160 : Prop :=
  (∀ a11 a12 a13 a22 a23 a33 : ℂ, ∃! α : Matrix (Fin 4) (Fin 4) ℂ,
    αᵀ = α ∧ (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0)
    ∧ α 0 0 = a11 ∧ α 0 1 = a12 ∧ α 0 2 = a13 ∧ α 1 1 = a22 ∧ α 1 2 = a23 ∧ α 2 2 = a33)
  ∧ (∀ (κ : ℝ) (α β : Matrix (Fin 4) (Fin 4) ℂ), κ ≠ 0 → αᵀ = α → βᵀ = β →
      (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) → (∀ μ : Fin 4, β μ 0 + Complex.I * β μ 3 = 0) →
      α 1 1 - α 2 2 = β 1 1 - β 2 2 → α 1 2 = β 1 2 →
      ∀ (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
        ∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = t9x (wave14 β f) κ μ σ y)
  ∧ (∀ (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ), κ ≠ 0 → αᵀ = α → (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
      α 1 1 - α 2 2 = 0 → α 1 2 = 0 →
      ∀ (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) → ∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = 0)
  ∧ (∀ (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ), κ ≠ 0 → αᵀ = α → (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
      (α 1 1).im = 0 → (α 2 2).im = 0 → (α 1 2).im = 0 →
      ∀ (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) → deriv f (y 0 - y 3) ≠ 0 →
        t9x (wave14 α f) κ 3 0 y = 0 → α 1 1 - α 2 2 = 0 ∧ α 1 2 = 0)
  ∧ ∀ (κ : ℝ) (f : ℝ → ℝ) (y : Pt), κ ≠ 0 → DifferentiableAt ℝ f (y 0 - y 3) →
      ∀ μ σ : Fin 4, t9x (wave14 (aProper 1 Complex.I) f) κ μ σ y = 0

/-- p. 160, (17), "Zunächst bemerken wir, daß mit Rücksicht auf (15) das Koeffizientenschema der α_μν der energiefreien
Welle folgendes ist: … wobei α, β, γ, δ vier voneinander unabhängig wählbare Zahlen bedeuten": (i) a symmetric α with
(15) has α₂₂ = α₃₃ and α₂₃ = 0 exactly when it is (17) with α = α₁₁, β = α₁₂, γ = α₁₃, δ = α₂₂; (ii) every array (17) is
symmetric, satisfies (15) and has α₂₂ = α₃₃, α₂₃ = 0; (iii) (17) determines α, β, γ, δ. By `EqSix160` (iii)–(v) these
are the energy-free α when α₂₂, α₃₃, α₂₃ are real and f′ is not 0 everywhere, and only some of them over ℂ. -/
def Eq17 : Prop :=
  (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
    ((α 1 1 = α 2 2 ∧ α 1 2 = 0) ↔ α = scheme17 (α 0 0) (α 0 1) (α 0 2) (α 1 1)))
  ∧ (∀ a b c d : ℂ, (scheme17 a b c d)ᵀ = scheme17 a b c d
      ∧ (∀ μ : Fin 4, scheme17 a b c d μ 0 + Complex.I * scheme17 a b c d μ 3 = 0)
      ∧ scheme17 a b c d 1 1 = scheme17 a b c d 2 2 ∧ scheme17 a b c d 1 2 = 0)
  ∧ ∀ a b c d a' b' c' d' : ℂ, scheme17 a b c d = scheme17 a' b' c' d' → a = a' ∧ b = b' ∧ c = c' ∧ d = d'

/-- p. 160, the two "reelle": "Hierbei bedeuten das α_μν reelle Konstanten, f, eine reelle Funktion von (x₁ + ix₄)"
and "Die λ_ν bedeuten vier reelle, unendlich kleine Konstanten, φ eine reelle Funktion des Argumentes (x₁ + ix₄)":
(i) for α with real entries, (15) holds exactly when α_μ1 = α_μ4 = 0 for every μ; (ii) (17) with real α, β, γ, δ has
real entries where no index or both indices are 4 and imaginary entries where one index is 4 (the convention of
p. 158 for T_μν); (iii) for λ₁, λ₂, λ₃ real and λ₄ = im with m real, x′₁, x′₂, x′₃ of (19) are real and x′₄ is
imaginary (x′₄ = it′, t′ real), and α = λ₁ − iλ₄, δ = −λ₁ − iλ₄ of `Eq21` are real; (iv) for real λ with
λ₄ φ(x₁ − t) ≠ 0, x′₄ of (19) is not imaginary, and for real λ with λ₄ ≠ 0, λ₁ − iλ₄ is not real. -/
def EqReal160 : Prop :=
  (∀ A : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ μ : Fin 4, (A μ 0 : ℂ) + Complex.I * (A μ 3 : ℂ) = 0) ↔ ∀ μ : Fin 4, A μ 0 = 0 ∧ A μ 3 = 0)
  ∧ (∀ a b c d : ℝ,
      (∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → (scheme17 a b c d i j).im = 0)
      ∧ (∀ i : Fin 4, i ≠ 3 → (scheme17 a b c d i 3).re = 0 ∧ (scheme17 a b c d 3 i).re = 0)
      ∧ (scheme17 a b c d 3 3).im = 0)
  ∧ (∀ (l0 l1 l2 m : ℝ) (φ : ℝ → ℝ) (z : Pt),
      (∀ ν : Fin 4, ν ≠ 3 → (coord19 ![(l0 : ℂ), (l1 : ℂ), (l2 : ℂ), Complex.I * m] φ z ν).im = 0)
      ∧ (coord19 ![(l0 : ℂ), (l1 : ℂ), (l2 : ℂ), Complex.I * m] φ z 3).re = 0
      ∧ ((l0 : ℂ) - Complex.I * (Complex.I * m)).im = 0 ∧ (-(l0 : ℂ) - Complex.I * (Complex.I * m)).im = 0)
  ∧ ∀ (l : Fin 4 → ℝ) (φ : ℝ → ℝ) (z : Pt),
      (l 3 * φ (z 0 - z 3) ≠ 0 → (coord19 (fun ν => (l ν : ℂ)) φ z 3).re ≠ 0)
      ∧ (l 3 ≠ 0 → ((l 0 : ℂ) - Complex.I * (l 3 : ℂ)).im ≠ 0)

/-- pp. 160–161, (18), (19), the ds² row and the γ array, "Es sei nun ein feldfreier Raum betrachtet, dessen
Linienelement ds in bezug auf geeignet gewählte Koordinaten (x′₁, x′₂, x′₃, x′₄) sich in der Form −ds² = dx′₁² + dx′₂²
+ dx′₃² + dx′₄² ausdrücken läßt. Wir führen nun neue Koordinaten x₁, x₂, x₃, x₄ ein auf Grund der Substitution
x′_ν = x_ν − λ_ν φ(x₁ + ix₄). … Aus (18) und (19) folgt, wenn man Größen zweiten Grades bezüglich der λ
vernachlässigt, ds² = −Σ_ν dx′_ν² = −Σ_ν dx_ν² + 2φ′(dx₁ + idx₄) Σ_ν λ_ν dx_ν. Hieraus ergeben sich für die
zugehörigen γ_μν die Werte": (i) for φ differentiable at x₁ − t, ∂x′_ν/∂x_μ (x₄ = it) is δ_νμ − λ_ν φ′ c_μ;
(ii) with J that array and φ′ = p, −Σ_ν (Σ_μ J_νμ dx_μ)² = −Σ_ν dx_ν² + 2p(dx₁ + idx₄) Σ_ν λ_ν dx_ν
− p² (Σ_ν λ_ν²)(dx₁ + idx₄)² for all dx, exactly (the last term is of the second degree in λ); (iii) the g_μν of the
new system, −JᵀJ, are −δ_μν + p · (the γ array of p. 161) − p² (Σ_ν λ_ν²) c_μ c_ν; (iv) along ελ the first-order part
of −JᵀJ is p times the γ array. -/
def Eq19 : Prop :=
  (∀ (l : Fin 4 → ℂ) (φ : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ φ (y 0 - y 3) →
    ∀ ν μ : Fin 4, pdx (fun z => coord19 l φ z ν) μ y = jac19 l ((deriv φ (y 0 - y 3) : ℝ) : ℂ) ν μ)
  ∧ (∀ (l dx : Fin 4 → ℂ) (p : ℂ),
      -∑ ν, (∑ μ, jac19 l p ν μ * dx μ) ^ 2
        = -∑ ν, dx ν ^ 2 + 2 * p * (dx 0 + Complex.I * dx 3) * ∑ ν, l ν * dx ν
          - p ^ 2 * (∑ ν, l ν ^ 2) * (dx 0 + Complex.I * dx 3) ^ 2)
  ∧ (∀ (l : Fin 4 → ℂ) (p : ℂ),
      -((jac19 l p)ᵀ * jac19 l p) = -1 + p • gam161 l - (p ^ 2 * ∑ ν, l ν ^ 2) • Matrix.vecMulVec cw cw)
  ∧ ∀ (l : Fin 4 → ℂ) (p : ℂ) (μ ν : Fin 4),
      HasDerivAt (fun ε : ℝ => (-((jac19 ((ε : ℂ) • l) p)ᵀ * jac19 ((ε : ℂ) • l) p)) μ ν) (p * gam161 l μ ν) 0

/-- p. 161, (20), "und hieraus für die γ′_μν": (i) (3) applied to φ′ times the γ array is φ′ times (20), with
iλ₁ + λ₄ as the first entry of the fourth row; (ii) (20) as printed, with iλ₂ + λ₄ there, is (3) of the γ array
exactly when λ₁ = λ₂. -/
def Eq20 : Prop :=
  (∀ (l : Fin 4 → ℂ) (p : ℂ), prime3x (p • gam161 l) = p • gp20 l)
  ∧ ∀ l : Fin 4 → ℂ, gp20lit l = prime3x (gam161 l) ↔ l 0 = l 1

/-- p. 161, (21), "Setzen wir noch fest, daß die Funktion φ in (19) mit der Funktion f in (14) durch die Beziehung
φ′ = f verknüpft sei, so zeigt sich, daß abgesehen von der Bezeichnung der Konstanten die γ′_μν gemäß (20) mit den
γ′_μν gemäß (14) und (17) vollkommen übereinstimmen. Diejenigen Gravitationswellen, welche keine Energie
transportieren, lassen sich also aus einem feldfreien System durch bloße Koordinatentransformation erzeugen": (i) (20)
is (17) with α = λ₁ − iλ₄, β = λ₂, γ = λ₃, δ = −λ₁ − iλ₄; (ii) every array (17) is (20) for exactly one λ; (iii) with
φ′ = f, (3) applied to φ′(x₁ − t) times the γ array is the wave (14) with that array (17), at every point; (iv) every
symmetric α with (15), α₂₂ = α₃₃ and α₂₃ = 0 is (20) for some λ. -/
def Eq21 : Prop :=
  (∀ l : Fin 4 → ℂ, gp20 l = scheme17 (l 0 - Complex.I * l 3) (l 1) (l 2) (-l 0 - Complex.I * l 3))
  ∧ (∀ a b c d : ℂ, ∃! l : Fin 4 → ℂ, gp20 l = scheme17 a b c d)
  ∧ (∀ (l : Fin 4 → ℂ) (φ f : ℝ → ℝ), (∀ s, HasDerivAt φ (f s) s) →
      ∀ z : Pt, prime3x (((deriv φ (z 0 - z 3) : ℝ) : ℂ) • gam161 l)
        = wave14 (scheme17 (l 0 - Complex.I * l 3) (l 1) (l 2) (-l 0 - Complex.I * l 3)) f z)
  ∧ ∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
      α 1 1 = α 2 2 → α 1 2 = 0 → ∃ l : Fin 4 → ℂ, α = gp20 l

/-- p. 161, "Im eigentlichen Sinne real sind daher nur solche längs der x-Achse sich fortpflanzende Wellen, welche
einer Ausbreitung der Größen (γ′₂₂ − γ′₃₃)/2 und γ′₂₃ (bzw. der Größen (γ₂₂ − γ₃₃)/2 und γ₂₃) entsprechen. Diese
beiden Typen unterscheiden sich nicht dem Wesen, sondern nur der Orientierung nach voneinander. Das Wellenfeld ist
winkeldeformierend in der zur Fortpflanzungsrichtung senkrechten Ebene": (i) a symmetric α with (15) is (17) with
α₁₁, α₁₂, α₁₃, (α₂₂ + α₃₃)/2 plus `aProper ((α₂₂ − α₃₃)/2) α₂₃`, and its t_μσ are those of the latter (ϰ ≠ 0, f
differentiable at x₁ − t); (ii) under (3), (γ′₂₂ − γ′₃₃)/2 = (γ₂₂ − γ₃₃)/2 and γ′₂₃ = γ₂₃; (iii) the rotation by 45°
about the x₁-axis is orthogonal, carries `aProper a 0` into `aProper 0 (−a)` by the law of `Eq1` (iii), Λᵀ α Λ, carries
the wave (14) with α into the wave (14) with Λᵀ α Λ and the same f, and leaves the bracket of (16) unchanged;
(iv) for real a, b, `aProper a b` is 0 in every entry with an index 1 or 4, its entries α₂₂ + α₃₃ sum to 0 (no
first-order change of area in the plane of x₂, x₃), and for (a, b) ≠ 0 there are orthonormal u, v in that plane with
Σ_μν u_μ α_μν v_ν ≠ 0 (a right angle that changes in first order). -/
def EqTypes161 : Prop :=
  (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → (∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) →
    α = scheme17 (α 0 0) (α 0 1) (α 0 2) ((α 1 1 + α 2 2) / 2) + aProper ((α 1 1 - α 2 2) / 2) (α 1 2)
    ∧ ∀ (κ : ℝ) (f : ℝ → ℝ) (y : Pt), κ ≠ 0 → DifferentiableAt ℝ f (y 0 - y 3) →
        ∀ μ σ : Fin 4,
          t9x (wave14 α f) κ μ σ y = t9x (wave14 (aProper ((α 1 1 - α 2 2) / 2) (α 1 2)) f) κ μ σ y)
  ∧ (∀ G : Matrix (Fin 4) (Fin 4) ℂ,
      (prime3x G 1 1 - prime3x G 2 2) / 2 = (G 1 1 - G 2 2) / 2 ∧ prime3x G 1 2 = G 1 2)
  ∧ (rot45ᵀ * rot45 = 1
      ∧ (∀ a : ℂ, (rot45.map Complex.ofRealHom)ᵀ * aProper a 0 * rot45.map Complex.ofRealHom = aProper 0 (-a))
      ∧ (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt),
          (rot45.map Complex.ofRealHom)ᵀ * wave14 α f (rot45 *ᵥ z) * rot45.map Complex.ofRealHom
            = wave14 ((rot45.map Complex.ofRealHom)ᵀ * α * rot45.map Complex.ofRealHom) f z)
      ∧ ∀ a : ℂ, brk16 (aProper a 0) = brk16 (aProper 0 (-a)))
  ∧ ∀ a b : ℝ,
      (∀ μ ν : Fin 4, (μ = 0 ∨ μ = 3 ∨ ν = 0 ∨ ν = 3) → aProper a b μ ν = 0)
      ∧ aProper a b 1 1 + aProper a b 2 2 = 0
      ∧ ((a, b) ≠ (0, 0) → ∃ u v : Fin 4 → ℝ, u 0 = 0 ∧ u 3 = 0 ∧ v 0 = 0 ∧ v 3 = 0
          ∧ ∑ i, u i * v i = 0 ∧ ∑ i, u i ^ 2 = 1 ∧ ∑ i, v i ^ 2 = 1
          ∧ ∑ μ, ∑ ν, (u μ : ℂ) * aProper a b μ ν * (v ν : ℂ) ≠ 0)

end Einstein1918.Gravitationswellen
