import EinsteinFormal.Energiesatz1918.Defs54

/-!
# Statements: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 5's (24), (25) and the empty B, leg 54

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918). § 5, p. 458: (22), (23), "Bezeichnen wir die Klammergröße auf der linken Seite mit 𝔉_α, und integrieren wir
über das Innere einer im Räumlich-Unendlichen gelegenen das System einschließenden Fläche S, so erhalten wir" (24),
the two sentences after it, and (25); § 2, pp. 451–452, "Denkt man sich beispielsweise das Innere von B ebenfalls
leer …".

* (24) as the integral of (23) over a box at a time, for any four functions 𝔉_α that are C¹ near the box and any
  𝔘⁴₄ with Σ_α ∂𝔉_α/∂x_α = −𝔘⁴₄ there (the derivation uses nothing else; with 𝔉_α = `S23 κ g α 3 3` it is the
  printed row), with the derivative of ∫𝔉₄ under the integral sign (`Eq24`). As printed, "𝔉₃ cos nx₂" in the third
  term: that row is not the integral of (23) (`Eq24pr`, a control).
* "es muß also verschwinden, da das Integral sich nicht beständig in dem gleichen Sinne ändern kann", read as: a
  bounded function on ℝ with a constant derivative has derivative 0; boundedness is needed (`Eq24b`).
* "sie liefert mit Rücksicht auf (22) den Wert −M", in the first approximation, the field of a mass point of *Über
  Gravitationswellen* (11a), for ϰ > 0, M > 0, α = ϰM/4π and r > α: in closed form 𝔉_i = f(r) x_i, 𝔉₄ = 0; the radial
  flux 4πr³ f(r) = −M √((r − α)/(r + α)) (not identified with an integral over a sphere); the surface integral of (24)
  over the cube [−L, L]³ tends to −M. With (22) and the Galilean spatial part instead, every 𝔉_α is 0 (`EqSurf25`).
* (25), "M = ∫𝔘⁴₄ dx₁dx₂dx₃ = J₄" (its last member, "= E₀", is leg 55's), from (23) everywhere, the surface integrals
  over the cubes [−L, L]³ tending to −M and ∫ over them of 𝔘⁴₄ to a constant, both uniformly in time, and ∫𝔉₄ over the
  cubes tending to a bounded function of time (`Eq25`).
* The empty B, for ϰ ≠ 0: in the chart x₁ = ξ₁ + φ(ξ₁, ξ₂, ξ₃) of the Galilean world, with φ C³ of compact support and
  1 + ∂φ/∂ξ₁ > 0, the chart is one to one and Galilean outside the support of φ, 𝔘⁴₄ (no matter, no λ) is (φ₁₁φ₂₂ +
  φ₁₁φ₃₃ − φ₁₂² − φ₁₃²)/(2ϰ(1 + φ₁)), integrable, with J₄ = 0 (`EqEmpty451`); for ϰ > 0, at any point any value of the
  density is reached by some such φ, which, for a value other than 0, then also has the opposite sign somewhere
  (`EqEmpty451w`).

Not formalized here: the surface integral of (24) for the field (70) of the *Grundlage*; (24) on a surface other than a
box; that the field of a system at rest is, at spatial infinity, (11a) up to terms that do not reach the limit; the
conservation law (1) in the chart of the empty B; "E₀" of (25), (6) and § 2's four-vector (leg 55); "So kommen wir …
dazu, einem Integral mehr Realitätswert zuzumessen als seinen Differentialen".
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)

/-- (24), p. 458, "∫(𝔉₁ cos nx₁ + 𝔉₂ cos nx₂ + 𝔉₃ cos nx₃) dS + d/dx₄ ∫𝔉₄ dx₁dx₂dx₃ = −∫𝔘⁴₄ dx₁dx₂dx₃" (quoted with cos
nx₃ in the third term, where the print has cos nx₂: `Eq24pr`), on the box [a, b] at the time t: for four functions 𝔉_α
(`F α`) C¹ on an open set V that contains the box at the time t, with (23), Σ_α ∂𝔉_α/∂x_α = −𝔘⁴₄ (`u`), on V, the
derivative of ∫𝔉₄ at t is ∫∂𝔉₄/∂x₄, and the surface integral plus that derivative is −∫𝔘⁴₄. -/
def Eq24 : Prop :=
  ∀ (F : Fin 4 → Pt → ℝ) (u : Pt → ℝ) (V : Set Pt) (a b : Fin 3 → ℝ) (t : ℝ), IsOpen V → a ≤ b →
    (∀ ξ ∈ Set.Icc a b, pt3 ξ t ∈ V) → (∀ α, ContDiffOn ℝ 1 (F α) V) →
    (∀ x ∈ V, ∑ α, pd (F α) α x = -u x) →
    HasDerivAt (fun s => ∫ ξ in Set.Icc a b, F 3 (pt3 ξ s)) (∫ ξ in Set.Icc a b, pd (F 3) 3 (pt3 ξ t)) t ∧
    faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) a b + ∫ ξ in Set.Icc a b, pd (F 3) 3 (pt3 ξ t)
      = -∫ ξ in Set.Icc a b, u (pt3 ξ t)

/-- (24) as printed, with "𝔉₃ cos nx₂" in the third term, is not the integral of (23): four C¹ functions 𝔉_α and a
𝔘⁴₄ with (23) everywhere for which the printed row fails on the unit cube at the time 0 (a control). -/
def Eq24pr : Prop :=
  ∃ (F : Fin 4 → Pt → ℝ) (u : Pt → ℝ), (∀ α, ContDiff ℝ 1 (F α)) ∧ (∀ x, ∑ α, pd (F α) α x = -u x) ∧
    faceSum24pr (fun i ξ => F (Fin.castSucc i) (pt3 ξ 0)) 0 1
        + ∫ ξ in Set.Icc (0 : Fin 3 → ℝ) 1, pd (F 3) 3 (pt3 ξ 0)
      ≠ -∫ ξ in Set.Icc (0 : Fin 3 → ℝ) 1, u (pt3 ξ 0)

/-- p. 458, "muß dies auch beim zweiten Gliede der linken Seite der Fall sein; es muß also verschwinden, da das
Integral sich nicht beständig in dem gleichen Sinne ändern kann": a function of the time with a constant derivative
that stays bounded has derivative 0; without boundedness the derivative need not vanish. -/
def Eq24b : Prop :=
  (∀ (Φ : ℝ → ℝ) (c : ℝ), (∀ s, HasDerivAt Φ c s) → (∃ B, ∀ s, |Φ s| ≤ B) → c = 0) ∧
  ¬ ∀ (Φ : ℝ → ℝ) (c : ℝ), (∀ s, HasDerivAt Φ c s) → c = 0

/-- p. 458, "Die Ausrechnung des Flächenintegrals auf der linken Seite bietet keine Schwierigkeit, weil man sich im
Räumlich-Unendlichen auf die erste Näherung beschränken darf; sie liefert mit Rücksicht auf (22) den Wert −M", for ϰ >
0, M > 0 and α = ϰM/4π: (i) where r > α, in the field (11a) 𝔉_i = f(r) x_i with f(r) = −(α/(ϰr³)) √((r − α)/(r + α)) and
𝔉₄ = 0, and in the field with (22) and the Galilean spatial part every 𝔉_α = 0; (ii) for r > α, 4πr³ f(r), the flux of 𝔉
through the sphere of radius r (that identification is not stated), is −M √((r − α)/(r + α)); (iii) at every time the
surface integral of (24) for (11a) over the cube [−L, L]³ tends to −M as L → ∞. -/
def EqSurf25 : Prop :=
  ∀ (κ M α : ℝ), 0 < κ → 0 < M → α = κ * M / (4 * Real.pi) →
    (∀ x : Pt, α < rad3 x →
      (∀ i : Fin 3, S23 κ (g11a α) (Fin.castSucc i) 3 3 x = f11a κ α (rad3 x) * x (Fin.castSucc i)) ∧
      S23 κ (g11a α) 3 3 3 x = 0 ∧ ∀ a : Fin 4, S23 κ (g22f α) a 3 3 x = 0) ∧
    (∀ r : ℝ, α < r → 4 * Real.pi * r ^ 3 * f11a κ α r = -M * Real.sqrt ((r - α) / (r + α))) ∧
    ∀ t : ℝ, Tendsto (fun L => faceSum24 (fun i ξ => S23 κ (g11a α) (Fin.castSucc i) 3 3 (pt3 ξ t))
      (fun _ => -L) (fun _ => L)) atTop (𝓝 (-M))

/-- (25), p. 458, "Es ist also M = ∫𝔘⁴₄ dx₁dx₂dx₃ = J₄ = E₀" without its last member (E₀ is leg 55's): for four C¹
functions 𝔉_α with (23), Σ_α ∂𝔉_α/∂x_α = −𝔘⁴₄, everywhere ("Im ganzen Raume gilt exakt die Feldgleichung"), if the
surface integrals of (24) over the cubes [−L, L]³ tend to −M and the integrals of 𝔘⁴₄ over them to a constant J₀, both
uniformly in time ("sich mit der Zeit nicht ändern"), and ∫𝔉₄ over the cubes tends at every time to a bounded function Φ
of the time, then J₀ = M, Φ is constant, and where 𝔘⁴₄ is integrable over space at every time, its integral J₄ is M at
every time. -/
def Eq25 : Prop :=
  ∀ (F : Fin 4 → Pt → ℝ) (u : Pt → ℝ) (M J₀ : ℝ) (Φ : ℝ → ℝ),
    (∀ α, ContDiff ℝ 1 (F α)) → (∀ x, ∑ α, pd (F α) α x = -u x) →
    TendstoUniformly (fun L t => faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) (fun _ => -L) (fun _ => L))
      (fun _ => -M) atTop →
    TendstoUniformly (fun L t => ∫ ξ in cube3 L, u (pt3 ξ t)) (fun _ => J₀) atTop →
    (∀ t, Tendsto (fun L => ∫ ξ in cube3 L, F 3 (pt3 ξ t)) atTop (𝓝 (Φ t))) →
    (∃ B, ∀ t, |Φ t| ≤ B) →
    J₀ = M ∧ (∀ t₀ t₁, Φ t₀ = Φ t₁) ∧
      ((∀ t, Integrable (fun ξ => u (pt3 ξ t))) → ∀ t, ∫ ξ, u (pt3 ξ t) = M)

/-- pp. 451–452, "Denkt man sich beispielsweise das Innere von B ebenfalls leer, so hat das so definierte System zwar
eine verschwindende Gesamtenergie; aber man hat es durch Wahl der Koordinaten im Innern von B in der Hand, die
verschiedensten Energieverteilungen herbeizuführen, die allerdings alle das Integral 0 liefern": for φ C³ of compact
support with 1 + ∂φ/∂ξ₁ > 0, the chart x₁ = ξ₁ + φ(ξ), x₂ = ξ₂, x₃ = ξ₃, x₄ = ξ₄ of the Galilean world is one to one
and onto, the identity with the Galilean g_μν outside the support of φ; in it 𝔘⁴₄ of (16) with no matter and no λ is
(φ₁₁φ₂₂ + φ₁₁φ₃₃ − φ₁₂² − φ₁₃²)/(2ϰ(1 + φ₁)) at every point, integrable over space, and J₄ = 0 at every time. -/
def EqEmpty451 : Prop :=
  ∀ (κ : ℝ) (φ : (Fin 3 → ℝ) → ℝ), κ ≠ 0 → ContDiff ℝ 3 φ → HasCompactSupport φ → (∀ ξ, 0 < 1 + pd3 φ 0 ξ) →
    Function.Bijective (shear φ) ∧
    (∀ y, spat3 y ∉ tsupport φ → shear φ y = y ∧ gPull (shear φ) y = etaG) ∧
    (∀ y, U16 κ 0 0 (gPull (shear φ)) uRest 3 3 y = dens451 κ φ (spat3 y)) ∧
    ∀ t, Integrable (fun ξ => U16 κ 0 0 (gPull (shear φ)) uRest 3 3 (pt3 ξ t)) ∧
      Jsig (U16 κ 0 0 (gPull (shear φ)) uRest) Set.univ 3 t = 0

/-- "die verschiedensten Energieverteilungen", p. 452: for ϰ > 0, at any point ξ₀ any value c of the density of
`EqEmpty451` is reached by some admissible φ, and for c ≠ 0 that φ also gives the opposite sign somewhere. -/
def EqEmpty451w : Prop :=
  ∀ (κ : ℝ), 0 < κ → ∀ (ξ₀ : Fin 3 → ℝ) (c : ℝ), ∃ φ : (Fin 3 → ℝ) → ℝ,
    ContDiff ℝ 3 φ ∧ HasCompactSupport φ ∧ (∀ ξ, 0 < 1 + pd3 φ 0 ξ) ∧ dens451 κ φ ξ₀ = c ∧
      (c ≠ 0 → ∃ ξ, c * dens451 κ φ ξ < 0)

end Einstein1918.Energiesatz
