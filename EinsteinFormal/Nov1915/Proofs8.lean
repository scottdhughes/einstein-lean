import EinsteinFormal.Nov1915.Proofs7
import EinsteinFormal.Nov1915.Statements8

/-!
# Proofs of the statements for *Erklärung der Perihelbewegung des Merkur* (18 November 1915), §§ 1–2

Proves `EinsteinFormal.Nov1915.Statements8` on the calculus layer of the earlier legs:
* The jets of (4b): g4b α = (4) + α h with h_ρσ = −x_ρ x_σ/r³, h_44 = −1/r (`g4b_eq`); ∂r, ∂²r (`pd_rr`, `pd2_rr`,
  whence `Eq4b`); ∂h and ∂²h in closed form (`Dh`, `Eh`, `pd_h4`, `pd2_h4`); and the linearized vacuum equations
  Σ η^{αβ} ∂[μν, β]/∂x_α = 0 at the jet of h (`lin_vac`).
* The conditions (`Cond4b`): (4b) as −1 + (2 − α/r) e₄e₄ᵀ − (α/r³) x xᵀ, a spatial orthogonal O fixing x₄ and r;
  the limit from |x_μ x_ν|/r³ ≤ 1/r.
* |g_μν| = −(1 − α²/r²) by expansion along the first row (`det_g4b`).
* The first-order statements: Γ, the left side of (1) and Σ Γ Γ are α times (or α² times) functions of α continuous at
  0, through leg 7's `jΓ_smul`, `jL16a_smul` with g^{αβ} = (g4b α x)⁻¹, which is continuous in α
  (`continuousAt_matrix_inv`); the derivative at 0 is then the value at 0 (`ray_deriv`), and for the second order an
  `IsLittleO` against α² (`sq_littleO`). The left side of (1) is its jet expression by leg 7's `L16a_j` on
  {|α| < r}, where |g_μν| ≠ 0.
* "Index 4 once or three times": ∂h vanishes where 4 occurs an odd number of times (`Dh_odd`) and g^{ρ4} = 0
  (`inv_block`), so those Γ vanish for every α (`Γ_odd`).
* Σ_{α ≤ 3} ∂[μν, α]/∂x_α = 0 exactly: [μν, α] is linear in α, and its value for h is `lin_vac` without the α = 4
  term, which vanishes since nothing depends on x₄.
* (6c): the divergence of x_σ f(r) is 3f + r f′; the radial uniqueness through t³ f(t) − α²/(2t) having derivative 0
  on (0, ∞). (7c) by the chain rule for Φ(r). (11) by the chain rule for X(φ(s)) = 1/r(s), so dX/dφ = −(dr/ds)/B.
* At the end: witnesses that the hypotheses of `EqBracket` and `Eq11` are satisfiable, each fed to the theorem in an
  `example`.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4 Filter Topology Asymptotics Finset

/-! ## The jets of (4b) -/

/-- ∂x_i/∂x_c for the spatial coordinates: 1 if i = c is spatial, else 0. -/
def ee (i c : Fin 4) : ℝ := if i = c ∧ i ≠ 3 then 1 else 0

/-- 1 at (4, 4), else 0. -/
def tt (μ ν : Fin 4) : ℝ := if μ = 3 ∧ ν = 3 then 1 else 0

/-- The first-order part of (4b): g4b α = eta4 + α • h4. -/
noncomputable def h4 (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => -(xs x μ * xs x ν / rr x ^ 3) - tt μ ν / rr x

theorem g4b_eq (α : ℝ) (x : Pt) : g4b α x = eta4 + α • h4 x := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [g4b, eta4, h4, xs, tt, Matrix.add_apply] <;> ring

theorem pd_xs (x : Pt) (i c : Fin 4) : pd (fun y => xs y i) c x = ee i c := by
  by_cases hi : i = 3
  · subst i
    simp [xs, ee, pd_const]
  · have heq : (fun y : Pt => xs y i) = fun y => y i := by
      funext y
      simp [xs, hi]
    rw [heq, pd_of_hasFDerivAt (hasFDerivAt_apply i x)]
    simp [ee, hi, Pi.single_apply]

theorem contDiffAt_rr {x : Pt} (hx : rr x ≠ 0) : ContDiffAt ℝ 2 rr x := by
  have hq : ContDiffAt ℝ 2 (fun y : Pt => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) x := by
    fun_prop
  have hqne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro he
    apply hx
    simp [rr, he]
  change ContDiffAt ℝ 2 (fun y : Pt => Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) x
  exact hq.sqrt hqne

theorem rr_sq (x : Pt) : rr x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  unfold rr
  rw [Real.sq_sqrt (by positivity)]

theorem pd_coord (x : Pt) (i c : Fin 4) :
    pd (fun y : Pt => y i) c x = if i = c then 1 else 0 := by
  rw [pd_of_hasFDerivAt (hasFDerivAt_apply i x)]
  simp [Pi.single_apply]

theorem pd_rr {x : Pt} (hx : rr x ≠ 0) (c : Fin 4) : pd rr c x = xs x c / rr x := by
  have hd : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have hid : (fun y : Pt => rr y * rr y) =
      (fun y : Pt => (y 0 * y 0 + y 1 * y 1) + y 2 * y 2) := by
    funext y
    simpa only [pow_two] using rr_sq y
  have hrhs : pd (fun y : Pt => (y 0 * y 0 + y 1 * y 1) + y 2 * y 2) c x =
      2 * xs x c := by
    rw [pd_add (by fun_prop) (by fun_prop) c,
      pd_add (by fun_prop) (by fun_prop) c,
      pd_mul (by fun_prop) (by fun_prop) c,
      pd_mul (by fun_prop) (by fun_prop) c,
      pd_mul (by fun_prop) (by fun_prop) c]
    simp only [pd_coord]
    fin_cases c <;> simp [xs] <;> ring
  have h := congrArg (fun f : Pt → ℝ => pd f c x) hid
  rw [pd_mul hd hd c, hrhs] at h
  apply (eq_div_iff hx).2
  nlinarith

theorem pd2_rr {x : Pt} (hx : rr x ≠ 0) (a b : Fin 4) :
    pd2 rr a b x = (ee a b - xs x a * xs x b / rr x ^ 2) / rr x := by
  have hd : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have hxs : DifferentiableAt ℝ (fun y : Pt => xs y a) x := by
    by_cases ha : a = 3
    · simp [xs, ha]
    · simpa [xs, ha] using (hasFDerivAt_apply a x).differentiableAt
  have hF : DifferentiableAt ℝ (fun y : Pt => xs y a / rr y) x := by
    change DifferentiableAt ℝ (fun y : Pt => xs y a * (rr y)⁻¹) x
    exact hxs.mul (hd.inv hx)
  have hne : ∀ᶠ y in 𝓝 x, rr y ≠ 0 :=
    (contDiffAt_rr hx).continuousAt.eventually_ne hx
  have hpd : pd rr a =ᶠ[𝓝 x] (fun y => xs y a / rr y) :=
    hne.mono (fun y hy => pd_rr hy a)
  have hid : (fun y : Pt => rr y * (xs y a / rr y)) =ᶠ[𝓝 x]
      (fun y : Pt => xs y a) :=
    hne.mono (fun y hy => by field_simp [hy])
  have hprod := pd_eq_of_eventuallyEq hid b
  rw [pd_mul hd hF b, pd_xs, pd_rr hx b] at hprod
  change pd (pd rr a) b x = _
  rw [pd_eq_of_eventuallyEq hpd b]
  apply (eq_div_iff hx).2
  field_simp [hx] at hprod ⊢
  nlinarith

theorem eq4b : Eq4b := by
  intro α x hx ρ σ hρ hσ
  rw [pd2_rr hx]
  simp [g4b, ee, xs, hρ, hσ]
  field_simp [hx]
  ring

theorem contDiffAt_xs (x : Pt) (i : Fin 4) :
    ContDiffAt ℝ 2 (fun y : Pt => xs y i) x := by
  by_cases hi : i = 3 <;> simp [xs, hi] <;> fun_prop

theorem contDiffAt_h4 {x : Pt} (hx : rr x ≠ 0) (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun y => h4 y μ ν) x := by
  have hμ := contDiffAt_xs x μ
  have hν := contDiffAt_xs x ν
  have hr := contDiffAt_rr hx
  have ht : ContDiffAt ℝ 2 (fun _ : Pt => tt μ ν) x := contDiffAt_const
  have h := ((hμ.mul hν).div (hr.pow 3) (pow_ne_zero 3 hx)).neg.sub (ht.div hr hx)
  change ContDiffAt ℝ 2 (fun y : Pt => -(xs y μ * xs y ν / rr y ^ 3) - tt μ ν / rr y) x
  exact h

/-- ∂h_μν/∂x_c. -/
noncomputable def Dh (x : Pt) (c μ ν : Fin 4) : ℝ :=
  -(ee μ c * xs x ν + xs x μ * ee ν c) / rr x ^ 3 + 3 * (xs x μ * xs x ν * xs x c) / rr x ^ 5
    + tt μ ν * xs x c / rr x ^ 3

/-- ∂²h_μν/∂x_a∂x_b (∂ along x_a first). -/
noncomputable def Eh (x : Pt) (a b μ ν : Fin 4) : ℝ :=
  -(ee μ a * ee ν b + ee μ b * ee ν a) / rr x ^ 3
    + 3 * ((ee μ a * xs x ν + xs x μ * ee ν a) * xs x b) / rr x ^ 5
    + 3 * (ee μ b * xs x ν * xs x a + xs x μ * ee ν b * xs x a + xs x μ * xs x ν * ee a b) / rr x ^ 5
    - 15 * (xs x μ * xs x ν * xs x a * xs x b) / rr x ^ 7
    + tt μ ν * (ee a b / rr x ^ 3 - 3 * (xs x a * xs x b) / rr x ^ 5)

theorem differentiableAt_xs (x : Pt) (i : Fin 4) :
    DifferentiableAt ℝ (fun y : Pt => xs y i) x :=
  (contDiffAt_xs x i).differentiableAt (by norm_num)

theorem pd_div_fun {f g : Pt → ℝ} {x : Pt}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0 : g x ≠ 0) (c : Fin 4) :
    pd (fun y => f y / g y) c x =
      (pd f c x * g x - f x * pd g c x) / g x ^ 2 := by
  have hD : DifferentiableAt ℝ (fun y : Pt => f y / g y) x := by
    change DifferentiableAt ℝ (fun y : Pt => f y * (g y)⁻¹) x
    exact hf.mul (hg.inv h0)
  have hne : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.continuousAt.eventually_ne h0
  have hid : (fun y : Pt => g y * (f y / g y)) =ᶠ[𝓝 x] f :=
    hne.mono (fun y hy => by field_simp [hy])
  have h := pd_eq_of_eventuallyEq hid c
  rw [pd_mul hg hD c] at h
  field_simp [h0] at h ⊢
  nlinarith

theorem pd_pow_fun {f : Pt → ℝ} {x : Pt}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) (c : Fin 4) :
    pd (fun y => f y ^ n) c x = (n : ℝ) * f x ^ (n - 1) * pd f c x := by
  simp only [pd, fderiv_fun_pow n hf, smul_apply, nsmul_eq_mul, smul_eq_mul]

theorem differentiableAt_div_fun {f g : Pt → ℝ} {x : Pt}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  change DifferentiableAt ℝ (fun y => f y * (g y)⁻¹) x
  exact hf.mul (hg.inv h0)

theorem pd_h4 {x : Pt} (hx : rr x ≠ 0) (c μ ν : Fin 4) : pd (fun y => h4 y μ ν) c x = Dh x c μ ν := by
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have hμ := differentiableAt_xs x μ
  have hν := differentiableAt_xs x ν
  have hprod := hμ.mul hν
  have hq : DifferentiableAt ℝ (fun y : Pt => xs y μ * xs y ν / rr y ^ 3) x :=
    differentiableAt_div_fun hprod (hr.pow 3) (pow_ne_zero 3 hx)
  have ht : DifferentiableAt ℝ (fun y : Pt => tt μ ν / rr y) x :=
    differentiableAt_div_fun (differentiableAt_const (tt μ ν)) hr hx
  change pd (fun y : Pt => -(xs y μ * xs y ν / rr y ^ 3) - tt μ ν / rr y) c x = _
  have hsub := pd_sub hq.neg ht c
  change pd (fun y : Pt => -(xs y μ * xs y ν / rr y ^ 3) - tt μ ν / rr y) c x = _ at hsub
  rw [hsub]
  have hneg := pd_neg (x := x) (fun y : Pt => xs y μ * xs y ν / rr y ^ 3) c
  change pd (-(fun y : Pt => xs y μ * xs y ν / rr y ^ 3)) c x = _ at hneg
  rw [hneg]
  have hdq := pd_div_fun hprod (hr.pow 3) (pow_ne_zero 3 hx) c
  change pd (fun y : Pt => xs y μ * xs y ν / rr y ^ 3) c x =
    (pd (fun y : Pt => xs y μ * xs y ν) c x * rr x ^ 3 -
      xs x μ * xs x ν * pd (fun y : Pt => rr y ^ 3) c x) / (rr x ^ 3) ^ 2 at hdq
  have hdt := pd_div_fun (differentiableAt_const (tt μ ν)) hr hx c
  change pd (fun y : Pt => tt μ ν / rr y) c x =
    (pd (fun _ : Pt => tt μ ν) c x * rr x - tt μ ν * pd rr c x) / rr x ^ 2 at hdt
  have hm := pd_mul hμ hν c
  change pd (fun y : Pt => xs y μ * xs y ν) c x =
    xs x μ * pd (fun y : Pt => xs y ν) c x +
      xs x ν * pd (fun y : Pt => xs y μ) c x at hm
  rw [hdq, hdt, hm, pd_pow_fun hr 3 c]
  simp only [pd_const, pd_xs, pd_rr hx]
  dsimp [Dh]
  field_simp [hx]
  ring

theorem pd_xs_mul (x : Pt) (i j c : Fin 4) :
    pd (fun y : Pt => xs y i * xs y j) c x =
      ee i c * xs x j + xs x i * ee j c := by
  rw [pd_mul (differentiableAt_xs x i) (differentiableAt_xs x j) c,
    pd_xs, pd_xs]
  ring

theorem pd_xs_mul3 (x : Pt) (i j k c : Fin 4) :
    pd (fun y : Pt => xs y i * xs y j * xs y k) c x =
      ee i c * xs x j * xs x k + xs x i * ee j c * xs x k + xs x i * xs x j * ee k c := by
  have h := pd_mul ((differentiableAt_xs x i).mul (differentiableAt_xs x j))
      (differentiableAt_xs x k) c
  change pd (fun y : Pt => xs y i * xs y j * xs y k) c x =
    (xs x i * xs x j) * pd (fun y : Pt => xs y k) c x +
      xs x k * pd (fun y : Pt => xs y i * xs y j) c x at h
  rw [h, pd_xs_mul, pd_xs]
  ring

theorem pd_linear_xs (x : Pt) (a b μ ν : Fin 4) :
    pd (fun y : Pt => ee μ a * xs y ν + xs y μ * ee ν a) b x =
      ee μ a * ee ν b + ee μ b * ee ν a := by
  have h := pd_add ((differentiableAt_xs x ν).const_mul (ee μ a))
      ((differentiableAt_xs x μ).mul (differentiableAt_const (ee ν a))) b
  change pd (fun y : Pt => ee μ a * xs y ν + xs y μ * ee ν a) b x =
    pd (fun y : Pt => ee μ a * xs y ν) b x +
      pd (fun y : Pt => xs y μ * ee ν a) b x at h
  have hm := pd_mul (differentiableAt_xs x μ) (differentiableAt_const (ee ν a)) b
  change pd (fun y : Pt => xs y μ * ee ν a) b x =
    xs x μ * pd (fun _ : Pt => ee ν a) b x +
      ee ν a * pd (fun y : Pt => xs y μ) b x at hm
  rw [h, pd_const_mul (differentiableAt_xs x ν) (ee μ a) b, hm]
  simp only [pd_xs, pd_const, mul_zero]
  ring

theorem pd_div_rr3 {f : Pt → ℝ} {x : Pt}
    (hf : DifferentiableAt ℝ f x) (hx : rr x ≠ 0) (c : Fin 4) :
    pd (fun y => f y / rr y ^ 3) c x =
      pd f c x / rr x ^ 3 - 3 * f x * xs x c / rr x ^ 5 := by
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have h := pd_div_fun hf (hr.pow 3) (pow_ne_zero 3 hx) c
  change pd (fun y => f y / rr y ^ 3) c x =
    (pd f c x * rr x ^ 3 - f x * pd (fun y => rr y ^ 3) c x) / (rr x ^ 3) ^ 2 at h
  rw [h, pd_pow_fun hr 3 c, pd_rr hx c]
  field_simp [hx]
  ring

theorem pd_div_rr5 {f : Pt → ℝ} {x : Pt}
    (hf : DifferentiableAt ℝ f x) (hx : rr x ≠ 0) (c : Fin 4) :
    pd (fun y => f y / rr y ^ 5) c x =
      pd f c x / rr x ^ 5 - 5 * f x * xs x c / rr x ^ 7 := by
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have h := pd_div_fun hf (hr.pow 5) (pow_ne_zero 5 hx) c
  change pd (fun y => f y / rr y ^ 5) c x =
    (pd f c x * rr x ^ 5 - f x * pd (fun y => rr y ^ 5) c x) / (rr x ^ 5) ^ 2 at h
  rw [h, pd_pow_fun hr 5 c, pd_rr hx c]
  field_simp [hx]
  ring

theorem pd2_h4 {x : Pt} (hx : rr x ≠ 0) (a b μ ν : Fin 4) :
    pd2 (fun y => h4 y μ ν) a b x = Eh x a b μ ν := by
  let N : Pt → ℝ := fun y => ee μ a * xs y ν + xs y μ * ee ν a
  let P : Pt → ℝ := fun y => xs y μ * xs y ν * xs y a
  let Q : Pt → ℝ := fun y => tt μ ν * xs y a
  let F₁ : Pt → ℝ := fun y => -N y / rr y ^ 3
  let F₂ : Pt → ℝ := fun y => 3 * P y / rr y ^ 5
  let F₃ : Pt → ℝ := fun y => Q y / rr y ^ 3
  have hμ := differentiableAt_xs x μ
  have hν := differentiableAt_xs x ν
  have ha := differentiableAt_xs x a
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have hN : DifferentiableAt ℝ N x := by
    dsimp [N]
    exact ((hν.const_mul (ee μ a)).add
      (hμ.mul (differentiableAt_const (ee ν a))))
  have hP : DifferentiableAt ℝ P x := by
    dsimp [P]
    exact (hμ.mul hν).mul ha
  have hQ : DifferentiableAt ℝ Q x := by
    dsimp [Q]
    exact ha.const_mul (tt μ ν)
  have hF₁ : DifferentiableAt ℝ F₁ x :=
    differentiableAt_div_fun hN.neg (hr.pow 3) (pow_ne_zero 3 hx)
  have hF₂ : DifferentiableAt ℝ F₂ x :=
    differentiableAt_div_fun (hP.const_mul 3) (hr.pow 5) (pow_ne_zero 5 hx)
  have hF₃ : DifferentiableAt ℝ F₃ x :=
    differentiableAt_div_fun hQ (hr.pow 3) (pow_ne_zero 3 hx)
  have hNp : pd N b x = ee μ a * ee ν b + ee μ b * ee ν a := by
    dsimp [N]
    exact pd_linear_xs x a b μ ν
  have hPp : pd P b x = ee μ b * xs x ν * xs x a +
      xs x μ * ee ν b * xs x a + xs x μ * xs x ν * ee a b := by
    dsimp [P]
    exact pd_xs_mul3 x μ ν a b
  have hQp : pd Q b x = tt μ ν * ee a b := by
    dsimp [Q]
    rw [pd_const_mul ha (tt μ ν) b, pd_xs]
  have h₁ : pd F₁ b x =
      -(ee μ a * ee ν b + ee μ b * ee ν a) / rr x ^ 3 +
        3 * N x * xs x b / rr x ^ 5 := by
    have h := pd_div_rr3 hN.neg hx b
    change pd F₁ b x = pd (fun y => -N y) b x / rr x ^ 3 -
      3 * (-N x) * xs x b / rr x ^ 5 at h
    rw [h]
    have hneg := pd_neg (x := x) N b
    change pd (fun y => -N y) b x = -pd N b x at hneg
    rw [hneg, hNp]
    ring
  have h₂ : pd F₂ b x =
      3 * (ee μ b * xs x ν * xs x a + xs x μ * ee ν b * xs x a +
        xs x μ * xs x ν * ee a b) / rr x ^ 5 -
        15 * (xs x μ * xs x ν * xs x a * xs x b) / rr x ^ 7 := by
    have h := pd_div_rr5 (hP.const_mul 3) hx b
    change pd F₂ b x = pd (fun y => 3 * P y) b x / rr x ^ 5 -
      5 * (3 * P x) * xs x b / rr x ^ 7 at h
    rw [h, pd_const_mul hP 3 b, hPp]
    dsimp [P]
    ring
  have h₃ : pd F₃ b x =
      tt μ ν * (ee a b / rr x ^ 3 - 3 * (xs x a * xs x b) / rr x ^ 5) := by
    have h := pd_div_rr3 hQ hx b
    change pd F₃ b x = pd Q b x / rr x ^ 3 -
      3 * Q x * xs x b / rr x ^ 5 at h
    rw [h, hQp]
    dsimp [Q]
    ring
  have hne : ∀ᶠ y in 𝓝 x, rr y ≠ 0 :=
    (contDiffAt_rr hx).continuousAt.eventually_ne hx
  have hpd : pd (fun y => h4 y μ ν) a =ᶠ[𝓝 x] (fun y => Dh y a μ ν) :=
    hne.mono (fun y hy => pd_h4 hy a μ ν)
  have hsum : pd (fun y => Dh y a μ ν) b x =
      pd F₁ b x + pd F₂ b x + pd F₃ b x := by
    change pd (fun y => F₁ y + F₂ y + F₃ y) b x = _
    have h12 := pd_add hF₁ hF₂ b
    have h123 := pd_add (hF₁.add hF₂) hF₃ b
    change pd (fun y => F₁ y + F₂ y + F₃ y) b x =
      pd (fun y => F₁ y + F₂ y) b x + pd F₃ b x at h123
    change pd (fun y => F₁ y + F₂ y) b x = pd F₁ b x + pd F₂ b x at h12
    rw [h123, h12]
  change pd (pd (fun y => h4 y μ ν) a) b x = _
  rw [pd_eq_of_eventuallyEq hpd b, hsum, h₁, h₂, h₃]
  dsimp [Eh, N]
  ring

/-- The linearized vacuum field equations hold for h: Σ_αβ η^{αβ} ∂[μν, β]/∂x_α = 0 at the jet ∂²h. -/
theorem lin_vac {x : Pt} (hx : rr x ≠ 0) (μ ν : Fin 4) :
    ∑ α, ∑ β, eta4 α β * jdbr (Eh x) μ ν β α = 0 := by
  have hsq := rr_sq x
  have h01 := congrArg (fun t : ℝ => x 0 * x 1 * t) hsq
  have h02 := congrArg (fun t : ℝ => x 0 * x 2 * t) hsq
  have h12 := congrArg (fun t : ℝ => x 1 * x 2 * t) hsq
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four, eta4, jdbr, Eh, ee, xs, tt, Matrix.diagonal_apply] <;>
    field_simp [hx] <;>
    nlinarith [hsq, h01, h02, h12]

/-! ## The four conditions -/

def timeBasis : Pt := Pi.single 3 1

theorem rr_sq_xs (x : Pt) :
    rr x ^ 2 = ∑ i : Fin 4, (xs x i) ^ 2 := by
  have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  rw [rr, Real.sq_sqrt h0]
  simp [xs, Fin.sum_univ_succ, add_assoc]

theorem g4b_matrix (α : ℝ) (x : Pt) :
    g4b α x = -(1 : Matrix (Fin 4) (Fin 4) ℝ)
      + (2 - α / rr x) • Matrix.vecMulVec timeBasis timeBasis
      - (α / rr x ^ 3) • Matrix.vecMulVec (xs x) (xs x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g4b, timeBasis, xs, Matrix.vecMulVec,
      Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
      Pi.single_apply] <;> ring

theorem jac_mulVec (O : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    Nov11.jac (fun z => O.mulVec z) y = O := by
  ext i j
  have h : HasFDerivAt (fun z : Pt => (O.mulVec z) i)
      (∑ k : Fin 4, O i k • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => ℝ) k) y := by
    simpa [Matrix.mulVec, dotProduct] using
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        ((hasFDerivAt_apply k y).const_mul (O i k))))
  rw [Nov11.jac, Matrix.of_apply, pd_of_hasFDerivAt h]
  simp [Pi.single_apply]

theorem xs_sub_time (x : Pt) : xs x = x - x 3 • timeBasis := by
  ext i
  by_cases hi : i = 3 <;> simp [xs, timeBasis, hi]

theorem mulVec_timeBasis (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1) :
    O.mulVec timeBasis = timeBasis := by
  ext i
  by_cases hi : i = 3
  · subst i
    simp [timeBasis, h33]
  · simp [timeBasis, hi, (hmix i hi).1]

theorem transpose_mulVec_timeBasis (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1) :
    O.transpose.mulVec timeBasis = timeBasis := by
  ext i
  by_cases hi : i = 3
  · subst i
    simp [timeBasis, h33]
  · simp [timeBasis, hi, (hmix i hi).2]

theorem mulVec_time (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1)
    (y : Pt) : (O.mulVec y) 3 = y 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    (hmix 0 (by decide)).2, (hmix 1 (by decide)).2,
    (hmix 2 (by decide)).2, h33]

theorem xs_mulVec (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1)
    (y : Pt) : xs (O.mulVec y) = O.mulVec (xs y) := by
  rw [xs_sub_time, xs_sub_time, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mulVec_timeBasis O hmix h33, mulVec_time O hmix h33 y]

theorem orth_mulVec_sq (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O.transpose * O = 1) (v : Pt) :
    ∑ i : Fin 4, (O.mulVec v i) ^ 2 = ∑ i : Fin 4, (v i) ^ 2 := by
  calc
    ∑ i : Fin 4, (O.mulVec v i) ^ 2 = (O.mulVec v) ⬝ᵥ (O.mulVec v) := by
      simp [dotProduct, pow_two]
    _ = v ⬝ᵥ (O.transpose.mulVec (O.mulVec v)) :=
      (Matrix.dotProduct_transpose_mulVec O v (O.mulVec v)).symm
    _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
    _ = ∑ i : Fin 4, (v i) ^ 2 := by simp [dotProduct, pow_two]

theorem rr_mulVec (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O.transpose * O = 1)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1)
    (y : Pt) : rr (O.mulVec y) = rr y := by
  have hs := orth_mulVec_sq O hO (xs y)
  rw [← xs_mulVec O hmix h33 y, ← rr_sq_xs, ← rr_sq_xs] at hs
  have h1 : 0 ≤ rr y := Real.sqrt_nonneg _
  have h2 : 0 ≤ rr (O.mulVec y) := Real.sqrt_nonneg _
  nlinarith

theorem g4b_orth (α : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : O.transpose * O = 1)
    (hmix : ∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) (h33 : O 3 3 = 1)
    (y : Pt) : Nov11.gpull (g4b α) (fun z => O.mulVec z) y = g4b α y := by
  have ht := transpose_mulVec_timeBasis O hmix h33
  have hs : O.transpose.mulVec (xs (O.mulVec y)) = xs y := by
    rw [xs_mulVec O hmix h33 y, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  have hP : O.transpose * Matrix.vecMulVec timeBasis timeBasis * O =
      Matrix.vecMulVec timeBasis timeBasis := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, ht]
  have hQ : O.transpose * Matrix.vecMulVec (xs (O.mulVec y)) (xs (O.mulVec y)) * O =
      Matrix.vecMulVec (xs y) (xs y) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hs]
  rw [Nov11.gpull, jac_mulVec, g4b_matrix α (O.mulVec y), g4b_matrix α y,
    rr_mulVec O hO hmix h33 y]
  calc
    O.transpose * (-(1 : Matrix (Fin 4) (Fin 4) ℝ)
        + (2 - α / rr y) • Matrix.vecMulVec timeBasis timeBasis
        - (α / rr y ^ 3) • Matrix.vecMulVec (xs (O.mulVec y)) (xs (O.mulVec y))) * O
      = -(O.transpose * O)
        + (2 - α / rr y) • (O.transpose * Matrix.vecMulVec timeBasis timeBasis * O)
        - (α / rr y ^ 3) • (O.transpose *
          Matrix.vecMulVec (xs (O.mulVec y)) (xs (O.mulVec y)) * O) := by
            simp [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
              Matrix.mul_assoc]
    _ = _ := by rw [hO, hP, hQ]

theorem eta4_matrix : eta4 = -(1 : Matrix (Fin 4) (Fin 4) ℝ)
    + 2 • Matrix.vecMulVec timeBasis timeBasis := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta4, timeBasis, Matrix.vecMulVec, Matrix.neg_apply,
      Matrix.add_apply, Pi.single_apply]; norm_num

theorem g4b_eta_entry (α : ℝ) (x : Pt) (i j : Fin 4) :
    g4b α x i j = eta4 i j - (α / rr x) * (timeBasis i * timeBasis j)
      - (α / rr x ^ 3) * (xs x i * xs x j) := by
  rw [g4b_matrix, eta4_matrix]
  simp [Matrix.vecMulVec, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply]
  ring

theorem xs_sq_le_rr_sq (x : Pt) (i : Fin 4) : (xs x i) ^ 2 ≤ rr x ^ 2 := by
  rw [rr_sq_xs]
  fin_cases i <;> simp [xs, Fin.sum_univ_succ] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem abs_xs_le_rr (x : Pt) (i : Fin 4) : |xs x i| ≤ rr x := by
  have h := xs_sq_le_rr_sq x i
  have hr : 0 ≤ rr x := Real.sqrt_nonneg _
  nlinarith [abs_nonneg (xs x i), sq_abs (xs x i)]

theorem rankone_abs_le (α : ℝ) (x : Pt) (i j : Fin 4)
    (hr : 0 < rr x) :
    |(α / rr x ^ 3) * (xs x i * xs x j)| ≤ |α| / rr x := by
  have hp : |xs x i * xs x j| ≤ rr x ^ 2 := by
    calc
      |xs x i * xs x j| = |xs x i| * |xs x j| := abs_mul _ _
      _ ≤ rr x * rr x :=
        mul_le_mul (abs_xs_le_rr x i) (abs_xs_le_rr x j)
          (abs_nonneg _) (le_of_lt hr)
      _ = rr x ^ 2 := by ring
  calc
    |(α / rr x ^ 3) * (xs x i * xs x j)| =
        |α| * |xs x i * xs x j| / rr x ^ 3 := by
          rw [abs_mul, abs_div, abs_pow, abs_of_pos hr]
          ring
    _ ≤ |α| * rr x ^ 2 / rr x ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (abs_nonneg α))
        (pow_nonneg (le_of_lt hr) 3)
    _ = |α| / rr x := by field_simp

theorem rankone_tendsto (α : ℝ) (i j : Fin 4) :
    Tendsto (fun x : Pt => (α / rr x ^ 3) * (xs x i * xs x j))
      (comap rr atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hrr : Tendsto rr (comap rr atTop) atTop := tendsto_comap
  have hbound : Tendsto (fun x : Pt => |α| / rr x) (comap rr atTop) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrr).const_mul |α|
  refine squeeze_zero' (Filter.Eventually.of_forall fun x => abs_nonneg _) ?_ hbound
  filter_upwards [hrr.eventually_gt_atTop 0] with x hx
  exact rankone_abs_le α x i j hx

theorem cond4b : Cond4b := by
  intro α
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g4b, rr, Function.update]
  · intro O hO hmix h33 y
    exact g4b_orth α O hO hmix h33 y
  · intro x ρ hρ
    constructor <;> simp [g4b, hρ]
  · intro μ ν
    have hrr : Tendsto rr (comap rr atTop) atTop := tendsto_comap
    have htime : Tendsto (fun x : Pt => (α / rr x) * (timeBasis μ * timeBasis ν))
        (comap rr atTop) (𝓝 0) := by
      have h : Tendsto (fun x : Pt => α / rr x) (comap rr atTop) (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrr).const_mul α
      simpa using h.mul_const (timeBasis μ * timeBasis ν)
    simp_rw [g4b_eta_entry]
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := eta4 μ ν)).sub htime).sub (rankone_tendsto α μ ν)

/-! ## (6c) and (7c): the radial calculus -/

theorem radius_deriv (x : Pt) (hx : rr x ≠ 0) :
    HasFDerivAt rr
      ((1 / (2 * rr x)) •
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
         (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
         (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2)) x := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 x).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 x).pow 2
  have h2 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 x).pow 2
  have hq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro h
    apply hx
    simp [rr, h]
  have h := (h0.add h1).add h2 |>.sqrt hq
  convert h using 1
  · ext v; rfl
  · simp [rr, pow_one, nsmul_eq_mul]

theorem pd_radius (x : Pt) (hx : rr x ≠ 0) (σ : Fin 4) :
    pd rr σ x = xs x σ / rr x := by
  rw [pd_of_hasFDerivAt (radius_deriv x hx)]
  fin_cases σ <;> simp [xs, smul_apply, add_apply] <;> field_simp

theorem pd_radial (F : ℝ → ℝ) (x : Pt) (hx : rr x ≠ 0)
    (hF : DifferentiableAt ℝ F (rr x)) (σ : Fin 4) :
    pd (fun y => F (rr y)) σ x = deriv F (rr x) * (xs x σ / rr x) := by
  have h := hF.hasDerivAt.comp_hasFDerivAt x (radius_deriv x hx)
  change pd (F ∘ rr) σ x = _
  rw [pd_of_hasFDerivAt h]
  have hr := pd_radius x hx σ
  rw [pd_of_hasFDerivAt (radius_deriv x hx)] at hr
  change deriv F (rr x) *
      (((1 / (2 * rr x)) •
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
         (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
         (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2))
        (Pi.single σ 1)) = _
  rw [hr]

theorem pd_xs_self (x : Pt) (σ : Fin 4) :
    pd (fun y => xs y σ) σ x = if σ = 3 then 0 else 1 := by
  fin_cases σ
  · change pd (fun y : Pt => y 0) 0 x = 1
    rw [pd_of_hasFDerivAt (hasFDerivAt_apply 0 x)]
    simp
  · change pd (fun y : Pt => y 1) 1 x = 1
    rw [pd_of_hasFDerivAt (hasFDerivAt_apply 1 x)]
    simp
  · change pd (fun y : Pt => y 2) 2 x = 1
    rw [pd_of_hasFDerivAt (hasFDerivAt_apply 2 x)]
    simp
  · change pd (fun _ : Pt => (0 : ℝ)) 3 x = 0
    exact pd_const 0 3

theorem radial_div (F : ℝ → ℝ) (x : Pt) (hx : rr x ≠ 0)
    (hF : DifferentiableAt ℝ F (rr x)) :
    ∑ σ, pd (fun y => xs y σ * F (rr y)) σ x =
      3 * F (rr x) + rr x * deriv F (rr x) := by
  have hxs (σ : Fin 4) : DifferentiableAt ℝ (fun y => xs y σ) x := by
    fin_cases σ <;> simp [xs] <;> fun_prop
  have hFr : DifferentiableAt ℝ (fun y => F (rr y)) x :=
    (hF.hasDerivAt.comp_hasFDerivAt x (radius_deriv x hx)).differentiableAt
  have heq (σ : Fin 4) :
      pd (fun y => xs y σ * F (rr y)) σ x =
      xs x σ * (deriv F (rr x) * (xs x σ / rr x)) +
        F (rr x) * (if σ = 3 then 0 else 1) := by
    rw [pd_mul (hxs σ) hFr σ, pd_radial F x hx hF σ, pd_xs_self]
  simp_rw [heq]
  simp only [Fin.sum_univ_four]
  simp only [xs, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, zero_mul, add_zero]
  calc
    _ = 3 * F (rr x) +
        ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / rr x) * deriv F (rr x) := by ring
    _ = 3 * F (rr x) + rr x * deriv F (rr x) := by
      rw [← rr_sq]
      field_simp

/-- The first conjunct of `Eq6c`: the divergence of (6c). -/
theorem eq6c_div (α : ℝ) (x : Pt) (hx : rr x ≠ 0) : ∑ σ, pd (Γ6c α σ) σ x = -(α ^ 2 / (2 * rr x ^ 4)) := by
  let F : ℝ → ℝ := fun r => -(α / 2) / r ^ 3 * (1 - α / r)
  have hF : HasDerivAt F
      (3 * α / (2 * rr x ^ 4) - 2 * α ^ 2 / rr x ^ 5) (rr x) := by
    have hi := hasDerivAt_inv hx
    convert ((hi.pow 3).const_mul (-(α / 2))).add
      ((hi.pow 4).const_mul (α ^ 2 / 2)) using 1
    · ext t
      simp [F, div_eq_mul_inv, inv_pow]
      ring
    · simp [div_eq_mul_inv, inv_pow]
      ring
  have hΓ (σ : Fin 4) : Γ6c α σ = fun y => xs y σ * F (rr y) := by
    ext y
    simp [Γ6c, F]
    ring
  calc
    ∑ σ, pd (Γ6c α σ) σ x =
        ∑ σ, pd (fun y => xs y σ * F (rr y)) σ x := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [hΓ]
    _ = 3 * F (rr x) + rr x * deriv F (rr x) := radial_div F x hx hF.differentiableAt
    _ = -(α ^ 2 / (2 * rr x ^ 4)) := by
      rw [hF.deriv]
      dsimp [F]
      field_simp
      ring

/-- The third conjunct of `Eq6c`: the first-order part of (6c) is (6b). -/
theorem eq6c_first (x : Pt) (_hx : rr x ≠ 0) (σ : Fin 4) (hσ : σ ≠ 3) :
    HasDerivAt (fun α => Γ6c α σ x) (-(1 / 2) * x σ / rr x ^ 3) 0 := by
  have h1 : HasDerivAt (fun α : ℝ => -(α / 2) * x σ / rr x ^ 3)
      (-(1 / 2) * x σ / rr x ^ 3) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (-(1 / 2) * x σ / rr x ^ 3)) using 1
    · ext α; dsimp; ring
    · norm_num
  have h2 : HasDerivAt (fun α : ℝ => 1 - α / rr x) (-1 / rr x) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).div_const (rr x))) using 1
    · ext α; rfl
    · ring
  convert h1.mul h2 using 1
  · ext α
    simp [Γ6c, xs, hσ]
  · simp

/-- The last conjunct of `Eq6c`: the radial solutions of the divergence equation. -/
theorem eq6c_unique (α : ℝ) (f : ℝ → ℝ) (hf : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (hdiv : ∀ x : Pt, rr x ≠ 0 → ∑ σ, pd (fun y => xs y σ * f (rr y)) σ x = -(α ^ 2 / (2 * rr x ^ 4))) :
    ∃ c : ℝ, ∀ t, 0 < t → f t = -(α / 2) / t ^ 3 * (1 - α / t) + c / t ^ 3 := by
  have hODE (t : ℝ) (ht : 0 < t) :
      3 * f t + t * deriv f t = -(α ^ 2 / (2 * t ^ 4)) := by
    let x : Pt := ![t, 0, 0, 0]
    have hr : rr x = t := by
      simp [rr, x, Real.sqrt_sq (le_of_lt ht)]
    have hxr : rr x ≠ 0 := by rw [hr]; exact ne_of_gt ht
    have hft : DifferentiableAt ℝ f (rr x) := by rw [hr]; exact hf t ht
    have h := hdiv x hxr
    rw [radial_div f x hxr hft, hr] at h
    exact h
  let G : ℝ → ℝ := fun t => t ^ 3 * f t - (α ^ 2 / 2) * t⁻¹
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt G 0 t := by
    have hn : t ≠ 0 := ne_of_gt ht
    have hmul : HasDerivAt (fun u : ℝ => u ^ 3 * f u)
        (3 * t ^ 2 * f t + t ^ 3 * deriv f t) t := by
      convert ((hasDerivAt_id t).pow 3).mul ((hf t ht).hasDerivAt) using 1
      · ext u; rfl
      · simp
    have hinv : HasDerivAt (fun u : ℝ => (α ^ 2 / 2) * u⁻¹)
        (-(α ^ 2 / (2 * t ^ 2))) t := by
      convert (hasDerivAt_inv hn).const_mul (α ^ 2 / 2) using 1
      · simp [div_eq_mul_inv]
        ring
    convert hmul.sub hinv using 1
    · have ho := hODE t ht
      field_simp [hn] at ho ⊢
      nlinarith [ho]
  have hGdiff : DifferentiableOn ℝ G (Set.Ioi 0) := by
    intro t ht
    exact (hG t ht).differentiableAt.differentiableWithinAt
  have hGzero : Set.EqOn (deriv G) 0 (Set.Ioi 0) := by
    intro t ht
    exact (hG t ht).deriv
  let c : ℝ := G 1 + α / 2
  refine ⟨c, ?_⟩
  intro t ht
  have hconst : G t = G 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hGdiff hGzero ht (by norm_num)
  dsimp [G, c] at hconst ⊢
  have hn : t ≠ 0 := ne_of_gt ht
  field_simp [hn] at hconst ⊢
  nlinarith [hconst]

theorem eq7c : Eq7c := by
  intro α B x hx ν hν
  have hPhi : HasDerivAt (Phi7c α B)
      (α / (2 * rr x ^ 2) + 3 * α * B ^ 2 / (2 * rr x ^ 4)) (rr x) := by
    convert ((hasDerivAt_inv hx).add
      (((hasDerivAt_inv hx).pow 3).const_mul (B ^ 2))).const_mul (-(α / 2)) using 1
    · ext r
      simp [Phi7c, div_eq_mul_inv, inv_pow]
      ring
    · simp [div_eq_mul_inv]
      ring
  rw [pd_radial (Phi7c α B) x hx hPhi.differentiableAt ν, hPhi.deriv]
  simp only [xs, ite_eq_right hν]
  field_simp

/-! ## (3), Γ and (1) to first order -/

theorem continuous_rr : Continuous rr := by
  unfold rr; fun_prop

theorem eta4_inv : eta4⁻¹ = eta4 := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta4]

theorem g4b_apply (α : ℝ) (y : Pt) (μ ν : Fin 4) : g4b α y μ ν = eta4 μ ν + α * h4 y μ ν := by
  rw [g4b_eq]; simp [Matrix.add_apply, Matrix.smul_apply]

theorem g4b_zero (x : Pt) : g4b 0 x = eta4 := by
  rw [g4b_eq, zero_smul, add_zero]

theorem pd_g4b (α : ℝ) {y : Pt} (hy : rr y ≠ 0) (c μ ν : Fin 4) :
    pd (fun z => g4b α z μ ν) c y = α * Dh y c μ ν := by
  have hd : DifferentiableAt ℝ (fun z => h4 z μ ν) y := (contDiffAt_h4 hy μ ν).differentiableAt two_ne_zero
  simp only [g4b_apply]
  rw [pd_add (differentiableAt_const _) (hd.const_mul α), pd_const, pd_const_mul hd, pd_h4 hy]; ring

theorem isOpen_rr_ne : IsOpen {y : Pt | rr y ≠ 0} := isOpen_ne_fun continuous_rr continuous_const

theorem pd_g4b_ev (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (c μ ν : Fin 4) :
    pd (fun z => g4b α z μ ν) c =ᶠ[𝓝 x] fun y => α * pd (fun z => h4 z μ ν) c y := by
  filter_upwards [isOpen_rr_ne.mem_nhds hx] with y hy
  rw [pd_g4b α hy, pd_h4 hy]

theorem pd2_g4b (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (a b μ ν : Fin 4) :
    pd2 (fun z => g4b α z μ ν) a b x = α * Eh x a b μ ν := by
  show pd (pd (fun z => g4b α z μ ν) a) b x = _
  rw [pd_eq_of_eventuallyEq (pd_g4b_ev α hx a μ ν),
    pd_const_mul (differentiableAt_pd (contDiffAt_h4 hx μ ν) a)]
  rw [← pd2_h4 hx]; rfl

theorem jD_g4b (α : ℝ) {x : Pt} (hx : rr x ≠ 0) : jD (g4b α) x = α • Dh x := by
  funext c μ ν; simp only [jD, Pi.smul_apply, smul_eq_mul]; exact pd_g4b α hx c μ ν

theorem jE_g4b (α : ℝ) {x : Pt} (hx : rr x ≠ 0) : jE (g4b α) x = α • Eh x := by
  funext a b μ ν; simp only [jE, Pi.smul_apply, smul_eq_mul]; exact pd2_g4b α hx a b μ ν

/-- Γ for (4b) at a point: α times the jet expression with ∂h. -/
theorem Γ_g4b (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (μ ν σ : Fin 4) :
    Γ (g4b α) μ ν σ x = α * jΓ (g4b α x)⁻¹ (Dh x) μ ν σ := by
  have : Γ (g4b α) μ ν σ x = jΓ (g4b α x)⁻¹ (jD (g4b α) x) μ ν σ := rfl
  rw [this, jD_g4b α hx, jΓ_smul]

/-- The g^{μν} of (4b) are continuous in α at α = 0. -/
theorem inv_cont (x : Pt) (i j : Fin 4) : ContinuousAt (fun α : ℝ => (g4b α x)⁻¹ i j) 0 := by
  have hM : Continuous (fun α : ℝ => g4b α x) := by
    simp only [g4b_eq]; fun_prop
  have hdet : (g4b 0 x).det = -1 := by
    rw [g4b_zero]; simp [eta4, Matrix.det_diagonal, Fin.prod_univ_four]
  have hR : ContinuousAt Ring.inverse (g4b 0 x).det := by
    rw [hdet]
    exact NormedRing.inverse_continuousAt (Units.mk0 (-1 : ℝ) (by norm_num))
  have h1 : ContinuousAt (fun α : ℝ => (g4b α x)⁻¹) 0 :=
    ContinuousAt.comp (f := fun α : ℝ => g4b α x) (continuousAt_matrix_inv (g4b 0 x) hR) hM.continuousAt
  exact (continuous_id.matrix_elem i j).continuousAt.comp (f := fun α : ℝ => (g4b α x)⁻¹) h1

/-- |g_μν| of (4b). -/
theorem det_g4b (α : ℝ) {x : Pt} (hx : rr x ≠ 0) : (g4b α x).det = -(1 - α ^ 2 / rr x ^ 2) := by
  have hM : g4b α x = !![-1 - α / rr x ^ 3 * (x 0 * x 0), -(α / rr x ^ 3 * (x 0 * x 1)),
      -(α / rr x ^ 3 * (x 0 * x 2)), 0;
      -(α / rr x ^ 3 * (x 1 * x 0)), -1 - α / rr x ^ 3 * (x 1 * x 1), -(α / rr x ^ 3 * (x 1 * x 2)), 0;
      -(α / rr x ^ 3 * (x 2 * x 0)), -(α / rr x ^ 3 * (x 2 * x 1)), -1 - α / rr x ^ 3 * (x 2 * x 2), 0;
      0, 0, 0, 1 - α / rr x] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g4b] <;> ring
  have h3 : (g4b α x).det
      = (1 - α / rr x) * (-1 - α / rr x ^ 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [h3, ← rr_sq]; field_simp; ring

theorem eq3_first : Eq3_first := by
  intro x hx
  have hf : (fun α => (g4b α x).det) = fun α => -(1 - α ^ 2 / rr x ^ 2) := funext fun α => det_g4b α hx
  refine ⟨by rw [det_g4b 0 hx]; ring, ?_, fun α => det_g4b α hx⟩
  rw [hf]
  have := (((hasDerivAt_pow 2 (0 : ℝ)).div_const (rr x ^ 2)).const_sub 1).neg
  convert this using 1; simp

/-! ## Parity: components with the index 4 an odd number of times -/

/-- How often the index 4 occurs. -/
def cnt (a b c : Fin 4) : ℕ := (if a = 3 then 1 else 0) + (if b = 3 then 1 else 0) + (if c = 3 then 1 else 0)

theorem Dh_odd (x : Pt) (c μ ν : Fin 4) (h : Odd (cnt c μ ν)) : Dh x c μ ν = 0 := by
  rw [Nat.odd_iff] at h
  fin_cases c <;> fin_cases μ <;> fin_cases ν <;> simp [cnt] at h <;> simp [Dh, ee, xs, tt]

theorem jbr_odd (x : Pt) (μ ν a : Fin 4) (h : Odd (cnt μ ν a)) : jbr (Dh x) μ ν a = 0 := by
  have h1 : Odd (cnt ν μ a) := by simpa [cnt, add_comm, add_left_comm, add_assoc] using h
  have h2 : Odd (cnt a μ ν) := by simpa [cnt, add_comm, add_left_comm, add_assoc] using h
  simp only [jbr, Dh_odd x _ _ _ h1, Dh_odd x _ _ _ h, Dh_odd x _ _ _ h2]; ring

/-- The g^{μν} of (4b) have g^{ρ4} = g^{4ρ} = 0. -/
theorem inv_block (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (i : Fin 4) (hi : i ≠ 3) :
    (g4b α x)⁻¹ i 3 = 0 ∧ (g4b α x)⁻¹ 3 i = 0 := by
  by_cases hd : IsUnit (g4b α x).det
  · have h44 : g4b α x 3 3 ≠ 0 := by
      intro h0
      have : α = rr x := by
        simp [g4b] at h0; field_simp at h0; linarith
      rw [det_g4b α hx, this, div_self (pow_ne_zero 2 hx)] at hd; simp at hd
    have hc : ∀ k, k ≠ 3 → g4b α x k 3 = 0 ∧ g4b α x 3 k = 0 := by
      intro k hk; simp [g4b, hk]
    have e1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hd) i) 3
    have e2 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hd) 3) i
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Ne.symm hi, hi, ↓reduceIte] at e1 e2
    fin_cases i
    · simp only [(hc 1 (by decide)).1, (hc 2 (by decide)).1, (hc 0 (by decide)).1, (hc 1 (by decide)).2,
        (hc 2 (by decide)).2, (hc 0 (by decide)).2, mul_zero, zero_mul, zero_add, add_zero] at e1 e2
      exact ⟨(mul_eq_zero.mp e1).resolve_right h44, (mul_eq_zero.mp e2).resolve_left h44⟩
    · simp only [(hc 1 (by decide)).1, (hc 2 (by decide)).1, (hc 0 (by decide)).1, (hc 1 (by decide)).2,
        (hc 2 (by decide)).2, (hc 0 (by decide)).2, mul_zero, zero_mul, zero_add, add_zero] at e1 e2
      exact ⟨(mul_eq_zero.mp e1).resolve_right h44, (mul_eq_zero.mp e2).resolve_left h44⟩
    · simp only [(hc 1 (by decide)).1, (hc 2 (by decide)).1, (hc 0 (by decide)).1, (hc 1 (by decide)).2,
        (hc 2 (by decide)).2, (hc 0 (by decide)).2, mul_zero, zero_mul, zero_add, add_zero] at e1 e2
      exact ⟨(mul_eq_zero.mp e1).resolve_right h44, (mul_eq_zero.mp e2).resolve_left h44⟩
    · exact absurd rfl hi
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd]; simp

theorem Γ_odd (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (μ ν σ : Fin 4) (h : Odd (cnt μ ν σ)) :
    Γ (g4b α) μ ν σ x = 0 := by
  rw [Γ_g4b α hx]
  have hz : ∀ a, (g4b α x)⁻¹ σ a * jbr (Dh x) μ ν a = 0 := by
    intro a
    by_cases hsa : (σ = 3 ↔ a = 3)
    · have : cnt μ ν a = cnt μ ν σ := by
        simp only [cnt]; by_cases hs : σ = 3 <;> simp_all
      rw [jbr_odd x μ ν a (this ▸ h), mul_zero]
    · by_cases hs : σ = 3
      · have ha : a ≠ 3 := fun ha => hsa ⟨fun _ => ha, fun _ => hs⟩
        rw [hs, (inv_block α hx a ha).2, zero_mul]
      · have ha : a = 3 := by by_contra ha; exact hsa ⟨fun h => absurd h hs, fun h => absurd h ha⟩
        rw [ha, (inv_block α hx σ hs).1, zero_mul]
  simp only [jΓ, hz, sum_const_zero, neg_zero, mul_zero]

/-! ## First-order values -/

theorem G_cont (x : Pt) (μ ν σ : Fin 4) : ContinuousAt (fun α => jΓ (g4b α x)⁻¹ (Dh x) μ ν σ) 0 := by
  have hH := inv_cont x
  simp only [jΓ]
  exact (tendsto_finsetSum _ (fun a _ => (hH σ a).mul continuousAt_const)).neg

theorem eq6a : Eq6a := by
  intro x hx ρ σ τ hρ hσ hτ
  have hd := ray_deriv (f := fun α => Γ (g4b α) ρ σ τ x) (fun α => Γ_g4b α hx ρ σ τ) (G_cont x ρ σ τ)
  refine ⟨by rw [Γ_g4b 0 hx]; ring, hd.congr_deriv ?_⟩
  rw [g4b_zero, eta4_inv]
  have hr := hx
  fin_cases ρ <;> fin_cases σ <;> fin_cases τ <;> simp at hρ hσ hτ <;>
    simp [jΓ, jbr, Dh, eta4, ee, xs, tt, Fin.sum_univ_four] <;> field_simp <;> ring

theorem eq6b : Eq6b := by
  intro x hx
  refine ⟨fun σ hσ => ?_, fun α μ ν σ h => Γ_odd α hx μ ν σ h⟩
  have h1 := ray_deriv (f := fun α => Γ (g4b α) 3 3 σ x) (fun α => Γ_g4b α hx 3 3 σ) (G_cont x 3 3 σ)
  have h2 := ray_deriv (f := fun α => Γ (g4b α) 3 σ 3 x) (fun α => Γ_g4b α hx 3 σ 3) (G_cont x 3 σ 3)
  refine ⟨by rw [Γ_g4b 0 hx]; ring, by rw [Γ_g4b 0 hx]; ring, h1.congr_deriv ?_, h2.congr_deriv ?_⟩ <;>
  · rw [g4b_zero, eta4_inv]
    fin_cases σ <;> simp at hσ <;> simp [jΓ, jbr, Dh, eta4, ee, xs, tt, Fin.sum_univ_four] <;> field_simp

/-! ## Second order (p. 835) -/

theorem sq_littleO {f K : ℝ → ℝ} (hf : ∀ s, f s = s ^ 2 * K s) (hK : ContinuousAt K 0) :
    (fun s => f s - s ^ 2 * K 0) =o[𝓝 0] (fun s => s ^ 2) := by
  have he : (fun s => f s - s ^ 2 * K 0) = fun s => s ^ 2 * (K s - K 0) := by
    funext s; rw [hf]; ring
  rw [he]
  have hc : ContinuousAt (fun s => K s - K 0) 0 := hK.sub continuousAt_const
  have ht : Tendsto (fun s : ℝ => K s - K 0) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
  simpa using (isBigO_refl (fun s : ℝ => s ^ 2) (𝓝 0)).mul_isLittleO ((isLittleO_one_iff ℝ).mpr ht)

/-- Σ_στ Γ^σ_4τ Γ^τ_4σ for (4b): α² times a function continuous at 0. -/
noncomputable def KGG (x : Pt) (α : ℝ) : ℝ :=
  ∑ σ, ∑ τ, jΓ (g4b α x)⁻¹ (Dh x) 3 τ σ * jΓ (g4b α x)⁻¹ (Dh x) 3 σ τ

theorem GG_eq {x : Pt} (hx : rr x ≠ 0) (α : ℝ) :
    ∑ σ, ∑ τ, Γ (g4b α) 3 τ σ x * Γ (g4b α) 3 σ τ x = α ^ 2 * KGG x α := by
  simp only [Γ_g4b α hx, KGG, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem KGG_cont (x : Pt) : ContinuousAt (KGG x) 0 := by
  unfold KGG
  exact tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ =>
    (G_cont x 3 τ σ).mul (G_cont x 3 σ τ)

theorem KGG_zero {x : Pt} (hx : rr x ≠ 0) : KGG x 0 = 1 / (2 * rr x ^ 4) := by
  have hS := rr_sq x
  simp only [KGG, g4b_zero, eta4_inv]
  simp [jΓ, jbr, Dh, eta4, ee, xs, tt, Fin.sum_univ_four]
  field_simp
  rw [hS]; ring

theorem eq835 : Eq835 := by
  intro x hx
  have h := sq_littleO (fun α => GG_eq hx α) (KGG_cont x)
  rw [KGG_zero hx] at h
  refine h.congr_left fun α => ?_
  ring


/-! ## The field equations (1) to first order -/

/-- The bracket of `jL16a_smul` for (4b): L16a = α · G16 α near α = 0. -/
noncomputable def G16 (x : Pt) (μ ν : Fin 4) (α : ℝ) : ℝ :=
  -∑ a, ∑ b, (α * jdH (g4b α x)⁻¹ (Dh x) a a b * jbr (Dh x) μ ν b + (g4b α x)⁻¹ a b * jdbr (Eh x) μ ν b a)
    + α * ∑ a, ∑ b, jΓ (g4b α x)⁻¹ (Dh x) μ b a * jΓ (g4b α x)⁻¹ (Dh x) ν a b

theorem L16a_g4b {α : ℝ} {x : Pt} (hα : |α| < rr x) (μ ν : Fin 4) :
    L16a (g4b α) μ ν x = α * G16 x μ ν α := by
  have hx : rr x ≠ 0 := (lt_of_le_of_lt (abs_nonneg α) hα).ne'
  set U : Set Pt := {y | |α| < rr y}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_rr
  have hne : ∀ y ∈ U, rr y ≠ 0 := fun y hy => (lt_of_le_of_lt (abs_nonneg α) hy).ne'
  have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g4b α y μ ν) U := by
    intro μ ν y hy
    simp only [g4b_apply]
    exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_h4 (hne y hy) μ ν))).contDiffWithinAt
  have hdet : ∀ y ∈ U, (g4b α y).det ≠ 0 := by
    intro y hy
    have hy' : |α| < rr y := hy
    rw [det_g4b α (hne y hy)]
    have h1 : α ^ 2 < rr y ^ 2 := by
      have := sq_lt_sq' (neg_lt_of_abs_lt hy') (lt_of_abs_lt hy'); simpa using this
    have h2 : α ^ 2 / rr y ^ 2 < 1 :=
      (div_lt_one (pow_pos (lt_of_le_of_lt (abs_nonneg α) hy') 2)).mpr h1
    intro h; linarith
  rw [L16a_j hU hC2 hdet hα μ ν, jD_g4b α hx, jE_g4b α hx, jL16a_smul]
  rfl

theorem G16_cont (x : Pt) (μ ν : Fin 4) : ContinuousAt (G16 x μ ν) 0 := by
  have hH := inv_cont x
  unfold G16
  simp only [jdH, jΓ]
  refine ContinuousAt.add (ContinuousAt.neg (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    ContinuousAt.add (ContinuousAt.mul (ContinuousAt.mul continuousAt_id (ContinuousAt.neg
      (tendsto_finsetSum _ fun ρ _ => tendsto_finsetSum _ fun σ _ =>
        ((hH a ρ).mul continuousAt_const).mul (hH σ b)))) continuousAt_const)
      ((hH a b).mul continuousAt_const))) (ContinuousAt.mul continuousAt_id
    (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (ContinuousAt.neg (tendsto_finsetSum _ fun c _ => (hH a c).mul continuousAt_const)).mul
      (ContinuousAt.neg (tendsto_finsetSum _ fun c _ => (hH b c).mul continuousAt_const))))

theorem G16_zero {x : Pt} (hx : rr x ≠ 0) (μ ν : Fin 4) : G16 x μ ν 0 = 0 := by
  simp only [G16, g4b_zero, eta4_inv, zero_mul, zero_add]
  rw [lin_vac hx μ ν]; simp

/-- Σ_{a ≤ 3} ∂[μν, a]/∂x_a for h, from the linearized equations: the a = 4 term vanishes (no x₄). -/
theorem sum3_jdbr {x : Pt} (hx : rr x ≠ 0) (μ ν : Fin 4) :
    ∑ a : Fin 3, jdbr (Eh x) μ ν a.castSucc a.castSucc = 0 := by
  have h := lin_vac hx μ ν
  have h3 : jdbr (Eh x) μ ν 3 3 = 0 := by simp [jdbr, Eh, ee, xs]
  simp only [Fin.sum_univ_four, eta4, Matrix.diagonal_apply] at h
  simp only [Fin.sum_univ_three]
  simp at h
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  have : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [this]
  linarith [h3]

theorem eq1_first : Eq1_first := by
  intro x hx μ ν
  have hr : 0 < rr x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
  have hev : (fun α => L16a (g4b α) μ ν x) =ᶠ[𝓝 0] fun α => α * G16 x μ ν α := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with α hα
    exact L16a_g4b (abs_lt.mpr hα) μ ν
  have hL : HasDerivAt (fun α => L16a (g4b α) μ ν x) 0 0 := by
    have := ray_deriv (f := fun α => α * G16 x μ ν α) (fun _ => rfl) (G16_cont x μ ν)
    rw [G16_zero hx] at this
    exact this.congr_of_eventuallyEq hev
  have hGG : HasDerivAt (fun α => ∑ a, ∑ b, Γ (g4b α) μ b a x * Γ (g4b α) ν a b x) 0 0 := by
    have := ray_deriv (f := fun α => ∑ a, ∑ b, Γ (g4b α) μ b a x * Γ (g4b α) ν a b x)
      (G := fun α => α * ∑ a, ∑ b, jΓ (g4b α x)⁻¹ (Dh x) μ b a * jΓ (g4b α x)⁻¹ (Dh x) ν a b)
      (fun α => by
        simp only [Γ_g4b α hx, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      (continuousAt_id.mul (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (G_cont x μ b a).mul (G_cont x ν a b)))
    simpa using this
  refine ⟨by rw [L16a_g4b (by simpa using hr) μ ν]; ring, hL, ?_, fun α => ?_⟩
  · have hfun : (fun α => ∑ a, pd (Γ (g4b α) μ ν a) a x)
        = fun α => L16a (g4b α) μ ν x - ∑ a, ∑ b, Γ (g4b α) μ b a x * Γ (g4b α) ν a b x := by
      funext α; simp only [L16a]; ring
    rw [hfun]; have := hL.sub hGG; rw [sub_zero] at this; exact this
  · have hbr : ∀ a : Fin 4, pd (br (g4b α) μ ν a) a x = α * jdbr (Eh x) μ ν a a := by
      intro a
      have hC : ∀ μ ν, ContDiffAt ℝ 2 (fun y => h4 y μ ν) x := fun μ ν => contDiffAt_h4 hx μ ν
      have hev : br (g4b α) μ ν a =ᶠ[𝓝 x] fun y => α * br h4 μ ν a y := by
        filter_upwards [isOpen_rr_ne.mem_nhds hx] with y hy
        simp only [br, pd_g4b α hy, pd_h4 hy]; ring
      rw [pd_eq_of_eventuallyEq hev, pd_const_mul (differentiableAt_br hC μ ν a), pd_br hC,
        pd2_h4 hx, pd2_h4 hx, pd2_h4 hx]
      simp only [jdbr]
    simp only [hbr, ← Finset.mul_sum, sum3_jdbr hx μ ν, mul_zero]

/-! ## (6c) -/

theorem eq6c : Eq6c := by
  refine ⟨fun α x hx => eq6c_div α x hx, fun x hx => ?_, fun x hx σ hσ => eq6c_first x hx σ hσ,
    fun α f hf hdiv => eq6c_unique α f hf hdiv⟩
  refine (eq835 x hx).congr_left fun α => ?_
  rw [eq6c_div α x hx]; ring

/-! ## § 2: the bracket and (11) -/

theorem eqBracket : EqBracket := by
  intro α A B r dr dφ hr hA hB
  rw [← hA, ← hB]
  field_simp
  ring

theorem eq11 : Eq11 := by
  intro α A B r φ X s dr dφ dX hr hB hrd hφd hXd horb henergy harea
  have hrne : r s ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun s' => X (φ s')) (dX * dφ) s := hXd.comp s hφd
  have h2 : HasDerivAt (fun s' => 1 / r s') (-dr / r s ^ 2) s := by
    have := hrd.inv hrne; simp only [one_div]; exact this
  have hfun : (fun s' => X (φ s')) = fun s' => 1 / r s' := funext horb
  rw [hfun] at h1
  have key : dX * dφ = -dr / r s ^ 2 := h1.unique h2
  have hdX : dX = -dr / B := by
    rw [eq_div_iff hB, ← harea]
    calc dX * (r s ^ 2 * dφ) = r s ^ 2 * (dX * dφ) := by ring
      _ = -dr := by rw [key]; field_simp
  have hdr : dr ^ 2 = 2 * A - 2 * Phi7c α B (r s) - B ^ 2 / r s ^ 2 := by
    have : r s ^ 2 * dφ ^ 2 = B ^ 2 / r s ^ 2 := by rw [← harea]; field_simp
    linarith
  rw [hdX, horb s, div_pow, neg_sq, hdr]
  simp only [Phi7c]
  field_simp
  ring


/-! ## The hypotheses of `EqBracket` and `Eq11` are satisfiable -/

/-- The hypotheses of `EqBracket` are satisfiable: r = 1, dr = 0, dφ = 1 under α = 2 give A = −½ and B = 1. -/
theorem eqBracket_satisfiable : ∃ α A B r dr dφ : ℝ, r ≠ 0 ∧
    1 / 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) - α / (2 * r) = A ∧ r ^ 2 * dφ = B :=
  ⟨2, -1 / 2, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩

example : True := by
  obtain ⟨α, A, B, r, dr, dφ, hr, hA, hB⟩ := eqBracket_satisfiable
  have _ := eqBracket α A B r dr dφ hr hA hB
  trivial

/-- The hypotheses of `Eq11` are satisfiable: the circle r ≡ 1, φ = s, X ≡ 1, at s = 0, under α = 1, B = 1 and A = −½
(the energy ½u² + Φ with u = 1 and Φ = −1). -/
theorem eq11_satisfiable : ∃ (α A B : ℝ) (r φ X : ℝ → ℝ) (s dr dφ dX : ℝ), 0 < r s ∧ B ≠ 0 ∧
    HasDerivAt r dr s ∧ HasDerivAt φ dφ s ∧ HasDerivAt X dX (φ s) ∧ (∀ s', X (φ s') = 1 / r s') ∧
    dr ^ 2 + r s ^ 2 * dφ ^ 2 = 2 * A - 2 * Phi7c α B (r s) ∧ r s ^ 2 * dφ = B :=
  ⟨1, -1 / 2, 1, fun _ => 1, id, fun _ => 1, 0, 0, 1, 0, one_pos, one_ne_zero, hasDerivAt_const 0 1,
    hasDerivAt_id 0, hasDerivAt_const _ 1, fun _ => by simp, by simp [Phi7c]; norm_num, by simp⟩

example : True := by
  obtain ⟨α, A, B, r, φ, X, s, dr, dφ, dX, hr, hB, hrd, hφd, hXd, horb, he, ha⟩ := eq11_satisfiable
  have _ := eq11 α A B r φ X s dr dφ dX hr hB hrd hφd hXd horb he ha
  trivial

end Einstein1915.Nov18
