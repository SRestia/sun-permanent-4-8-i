/-
Sun, arXiv:2207.13039v3, Conjecture 4.8(i) — assembled Lean 4 file.

Main result: `Sun48.sun_conj_4_8_i`. For an odd prime `p`, the permanent over `ZMod p` of the
zero-diagonal Cayley matrix `[(x+y)/(x-y)]` on the units `1, …, p-1` equals `1 - 2·(-1)^((p-1)/2)`.

Two published identities are taken as explicit hypotheses (not proved here):
* `SSX_Theorem_1_1`  — She–Sun–Xia, arXiv:2208.12167, Theorem 1.1;
* `HollowCauchyDet` — perfect-matching expansion of the zero-diagonal Cauchy determinant
  (She–Sun–Xia, Section 5, in the proof of Theorem 1.3(i); uses Guo–Li–Tao–Wei, arXiv:2206.02592).
Both are parameters of the final theorems; the file formalizes the derivation from them, not the identities.

`Sun48.sun_conj_4_8_i_rat` restates the result as Sun's original congruence between rational numbers:
`sunSum (p-1) - (1 - 2·(-1)^((p-1)/2)) = p·a/b` with integers `a, b`, `p ∤ b`.

Assembled from the work packages WPA.lean (expansion lemmas), WPB.lean (spectrum of `Amat`),
WPC.lean (main argument, reduction to the published statements, sanity checks),
WPE.lean (rational form).
Definitions and statements agree with Interface.lean.
-/
import Mathlib

open Matrix Finset

namespace Sun48

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal submatrix of `M` on the finset `T`. -/
abbrev psub (M : Matrix ι ι R) (T : Finset ι) : Matrix {x // x ∈ T} {x // x ∈ T} R :=
  M.submatrix Subtype.val Subtype.val

/-- For a fixed `T`: the permutations contributing to the `T`-term are exactly those fixing `Tᶜ`
pointwise, and they correspond to the permutations of `T`. -/
theorem sum_perm_fix_compl (w : Equiv.Perm ι → R) (d : ι → R) (M : Matrix ι ι R) (T : Finset ι) :
    ∑ σ : Equiv.Perm ι, w σ * ((∏ i ∈ T, M (σ i) i) * ∏ i ∈ Tᶜ, Matrix.diagonal d (σ i) i)
      = (∏ i ∈ Tᶜ, d i) *
          ∑ τ : Equiv.Perm {x // x ∈ T}, w (Equiv.Perm.ofSubtype τ) * ∏ i, M (τ i) i := by
  classical
  set f : Equiv.Perm ι → R := fun σ =>
    w σ * ((∏ i ∈ T, M (σ i) i) * ∏ i ∈ Tᶜ, Matrix.diagonal d (σ i) i) with hf
  set P : Equiv.Perm ι → Prop := fun σ => ∀ a, a ∉ T → σ a = a with hP
  have hzero : ∀ σ : Equiv.Perm ι, f σ ≠ 0 → P σ := by
    intro σ hσ
    by_contra hcon
    apply hσ
    simp only [hP, not_forall] at hcon
    obtain ⟨a, haT, ha⟩ := hcon
    have h0 : ∏ i ∈ Tᶜ, Matrix.diagonal d (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr haT) (Matrix.diagonal_apply_ne _ ha)
    simp only [hf, h0, mul_zero]
  have h1 : ∑ σ : Equiv.Perm ι, f σ = ∑ σ : {σ : Equiv.Perm ι // P σ}, f σ.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f]
    exact (Finset.sum_filter_of_ne (fun σ _ h => hzero σ h)).symm
  have h2 : ∑ σ : {σ : Equiv.Perm ι // P σ}, f σ.1
      = ∑ τ : Equiv.Perm {x // x ∈ T}, f (Equiv.Perm.ofSubtype τ) :=
    (Fintype.sum_equiv (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ T)) _ _ (fun τ => rfl)).symm
  have h3 : ∀ τ : Equiv.Perm {x // x ∈ T}, f (Equiv.Perm.ofSubtype τ)
      = (∏ i ∈ Tᶜ, d i) * (w (Equiv.Perm.ofSubtype τ) * ∏ i, M (τ i) i) := by
    intro τ
    have ha : ∏ i ∈ T, M (Equiv.Perm.ofSubtype τ i) i = ∏ i : {x // x ∈ T}, M (τ i) i := by
      rw [← Finset.prod_coe_sort T (fun i => M (Equiv.Perm.ofSubtype τ i) i)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Equiv.Perm.ofSubtype_apply_coe]
    have hb : ∏ i ∈ Tᶜ, Matrix.diagonal d (Equiv.Perm.ofSubtype τ i) i = ∏ i ∈ Tᶜ, d i := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (Finset.mem_compl.mp hi),
        Matrix.diagonal_apply_eq]
    simp only [hf, ha, hb]
    ring
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun τ _ => h3 τ)

/-- Common expansion with a general weight `w` on permutations. -/
theorem weighted_diagonal_add (w : Equiv.Perm ι → R) (d : ι → R) (M : Matrix ι ι R) :
    ∑ σ : Equiv.Perm ι, w σ * ∏ i, (Matrix.diagonal d + M) (σ i) i
      = ∑ T : Finset ι, (∏ i ∈ Tᶜ, d i) *
          ∑ τ : Equiv.Perm {x // x ∈ T}, w (Equiv.Perm.ofSubtype τ) * ∏ i, M (τ i) i := by
  classical
  have h1 : ∀ σ : Equiv.Perm ι, w σ * ∏ i, (Matrix.diagonal d + M) (σ i) i
      = ∑ T : Finset ι,
          w σ * ((∏ i ∈ T, M (σ i) i) * ∏ i ∈ Tᶜ, Matrix.diagonal d (σ i) i) := by
    intro σ
    have : ∏ i, (Matrix.diagonal d + M) (σ i) i
        = ∏ i, (M (σ i) i + Matrix.diagonal d (σ i) i) :=
      Finset.prod_congr rfl (fun i _ => by rw [Matrix.add_apply, add_comm])
    rw [this, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.compl_eq_univ_sdiff]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun T _ => sum_perm_fix_compl w d M T)

theorem permanent_diagonal_add (d : ι → R) (M : Matrix ι ι R) :
    (Matrix.diagonal d + M).permanent
      = ∑ T : Finset ι, (∏ i ∈ Tᶜ, d i) * (psub M T).permanent := by
  have h := weighted_diagonal_add (fun _ => (1 : R)) d M
  simp only [one_mul] at h
  simpa only [Matrix.permanent, Matrix.submatrix_apply] using h

theorem det_diagonal_add (d : ι → R) (M : Matrix ι ι R) :
    (Matrix.diagonal d + M).det
      = ∑ T : Finset ι, (∏ i ∈ Tᶜ, d i) * (psub M T).det := by
  have h := weighted_diagonal_add (fun σ => ((Equiv.Perm.sign σ : ℤ) : R)) d M
  simp only [Equiv.Perm.sign_ofSubtype] at h
  simpa only [Matrix.det_apply', Matrix.submatrix_apply] using h

end General

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- The zero-diagonal matrix `[x/(x-y)]` over `ZMod p`. -/
def Amat : Matrix (ZMod p)ˣ (ZMod p)ˣ (ZMod p) :=
  Matrix.of fun x y => if x = y then 0 else (x : ZMod p) / ((x : ZMod p) - (y : ZMod p))

/-! ## Helper lemmas for WP-B -/

/-- The eigenvalues of `Amat`: `λ_0 = -1`, `λ_m = m` for `1 ≤ m ≤ p - 2`. -/
def lam (m : ℕ) : ZMod p := if m = 0 then -1 else (m : ZMod p)

/-- `S_m = ∑_{u ≠ 1} u^m / (1 - u)`, the sum over the units of `ZMod p`. -/
def Ssum (m : ℕ) : ZMod p :=
  ∑ u : (ZMod p)ˣ, if u = 1 then 0 else (u : ZMod p) ^ m / (1 - (u : ZMod p))

theorem two_ne_zero_of_ne_two (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h2)

theorem one_sub_unit_ne_zero {u : (ZMod p)ˣ} (hu : u ≠ 1) : (1 : ZMod p) - (u : ZMod p) ≠ 0 := by
  intro h
  apply hu
  ext
  rw [Units.val_one]
  exact (sub_eq_zero.1 h).symm

theorem card_units_cast : ((Fintype.card (ZMod p)ˣ : ℕ) : ZMod p) = -1 := by
  rw [ZMod.card_units]
  have h1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [Nat.cast_sub h1]
  simp

theorem Ssum_zero (hp : p ≠ 2) : Ssum p 0 = -1 := by
  have h2 := two_ne_zero_of_ne_two p hp
  set f : (ZMod p)ˣ → ZMod p :=
    fun u => if u = 1 then 0 else (u : ZMod p) ^ 0 / (1 - (u : ZMod p)) with hf
  have h1 : Ssum p 0 = ∑ u : (ZMod p)ˣ, f u⁻¹ :=
    (Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) f).symm
  have h3 : Ssum p 0 + Ssum p 0 = ∑ u : (ZMod p)ˣ, (f u + f u⁻¹) := by
    rw [sum_add_distrib, ← h1]
    rfl
  have h4 : ∀ u : (ZMod p)ˣ, f u + f u⁻¹ = 1 - (if u = 1 then 1 else 0) := by
    intro u
    by_cases hu : u = 1
    · simp [hf, hu]
    · have hu' : u⁻¹ ≠ 1 := by simpa using hu
      have h5 := one_sub_unit_ne_zero p hu
      have h6 := one_sub_unit_ne_zero p hu'
      have h7 : (u : ZMod p) ≠ 0 := u.ne_zero
      simp only [hf, hu, hu', if_false, pow_zero, sub_zero]
      rw [Units.val_inv_eq_inv_val] at h6 ⊢
      have h8 : (u : ZMod p) - 1 ≠ 0 := by
        intro h; apply h5; rw [← neg_sub, h, neg_zero]
      field_simp
      ring
  have h9 : Ssum p 0 + Ssum p 0 = -2 := by
    rw [h3, sum_congr rfl (fun u _ => h4 u), sum_sub_distrib, sum_ite_eq' univ (1 : (ZMod p)ˣ)]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, mem_univ, if_true]
    rw [card_units_cast]
    ring
  have h10 : (2 : ZMod p) * (Ssum p 0 + 1) = 0 := by linear_combination h9
  rcases mul_eq_zero.1 h10 with h | h
  · exact absurd h h2
  · linear_combination h

theorem Ssum_succ (m : ℕ) :
    Ssum p (m + 1) = Ssum p m + 1 - ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ m := by
  have h : ∀ u : (ZMod p)ˣ,
      (if u = 1 then (0 : ZMod p) else (u : ZMod p) ^ (m + 1) / (1 - (u : ZMod p)))
        = (if u = 1 then 0 else (u : ZMod p) ^ m / (1 - (u : ZMod p)))
          + (if u = 1 then 1 else 0) - (u : ZMod p) ^ m := by
    intro u
    by_cases hu : u = 1
    · simp [hu]
    · have h5 := one_sub_unit_ne_zero p hu
      simp only [hu, if_false]
      field_simp
      ring
  unfold Ssum
  rw [sum_congr rfl (fun u _ => h u), sum_sub_distrib, sum_add_distrib,
    sum_ite_eq' univ (1 : (ZMod p)ˣ)]
  simp

theorem Ssum_eq (hp : p ≠ 2) (m : ℕ) (hm : m < p - 1) : Ssum p m = lam p m := by
  induction m with
  | zero => rw [Ssum_zero p hp]; simp [lam]
  | succ m ih =>
    have hm' : m < p - 1 := by omega
    rw [Ssum_succ, ih hm', FiniteField.sum_pow_units, ZMod.card]
    by_cases h0 : m = 0
    · subst h0
      simp [lam]
    · have hnd : ¬ (p - 1 ∣ m) := by
        intro hd
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
      simp [lam, h0, hnd]

/-- The vector `(y^m)_y` is an eigenvector of `Amat` with eigenvalue `λ_m` (`m < p - 1`). -/
theorem Amat_eigen (hp : p ≠ 2) (m : ℕ) (hm : m < p - 1) (x : (ZMod p)ˣ) :
    ∑ y : (ZMod p)ˣ, Amat p x y * (y : ZMod p) ^ m = lam p m * (x : ZMod p) ^ m := by
  rw [← Ssum_eq p hp m hm]
  unfold Ssum
  rw [sum_mul, ← Equiv.sum_comp (Equiv.mulLeft x)]
  refine sum_congr rfl fun u _ => ?_
  have hx : (x : ZMod p) ≠ 0 := x.ne_zero
  by_cases hu : u = 1
  · simp [Amat, hu]
  · have h5 := one_sub_unit_ne_zero p hu
    have hxu : x ≠ x * u := by
      intro h
      exact hu (by simpa using h.symm)
    have h6 : (x : ZMod p) - (x : ZMod p) * (u : ZMod p) ≠ 0 := by
      rw [← mul_one_sub]
      exact mul_ne_zero hx h5
    simp only [Amat, Matrix.of_apply, Equiv.coe_mulLeft, hxu, hu, if_false, Units.val_mul]
    field_simp
    ring

/-- Every nonzero element of `ZMod p` is one of the eigenvalues `λ_0, …, λ_{p-2}`. -/
theorem lam_surj (a : ZMod p) (ha : a ≠ 0) : ∃ i ∈ range (p - 1), lam p i = a := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hval : a.val < p := ZMod.val_lt a
  have hval0 : a.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  by_cases h : a.val = p - 1
  · refine ⟨0, by rw [mem_range]; omega, ?_⟩
    have h' : a = ((p - 1 : ℕ) : ZMod p) := by rw [← h, ZMod.natCast_zmod_val]
    rw [h', Nat.cast_sub hp1.le]
    simp [lam]
  · refine ⟨a.val, by rw [mem_range]; omega, ?_⟩
    simp [lam, hval0]

/-- The product over the eigenvalues. -/
theorem prod_one_add_lam :
    ∏ i ∈ range (p - 1), (1 + (Polynomial.X : Polynomial (ZMod p)) * Polynomial.C (lam p i))
      = 1 - Polynomial.X ^ (p - 1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (Finset.univ : Finset (ZMod p))
  · rw [card_univ, ZMod.card]
    have h1 : (∏ i ∈ range (p - 1),
        (1 + (Polynomial.X : Polynomial (ZMod p)) * Polynomial.C (lam p i))).natDegree ≤ p - 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ range (p - 1),
            (1 + (Polynomial.X : Polynomial (ZMod p)) * Polynomial.C (lam p i)).natDegree
          ≤ ∑ _i ∈ range (p - 1), 1 := sum_le_sum fun i _ => by compute_degree
        _ = p - 1 := by simp
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (show _ < p by omega)
  · rw [card_univ, ZMod.card]
    have h1 : (1 - (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)).natDegree ≤ p - 1 := by
      compute_degree
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (show _ < p by omega)
  · intro t _
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow]
    by_cases ht : t = 0
    · subst ht
      have : p - 1 ≠ 0 := by omega
      simp [this]
    · rw [ZMod.pow_card_sub_one_eq_one ht, sub_self]
      obtain ⟨i, hi, hlam⟩ := lam_surj p (-t⁻¹) (neg_ne_zero.2 (inv_ne_zero ht))
      refine prod_eq_zero hi ?_
      rw [hlam]
      field_simp
      ring

theorem det_one_add_X_smul_Amat (hp : p ≠ 2) :
    (1 + (Polynomial.X : Polynomial (ZMod p)) • (Amat p).map Polynomial.C).det
      = 1 - Polynomial.X ^ (p - 1) := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  let e : (ZMod p)ˣ ≃ Fin (p - 1) := Fintype.equivFinOfCardEq hcard
  let V : Matrix (ZMod p)ˣ (ZMod p)ˣ (ZMod p) := Matrix.of fun y z => (y : ZMod p) ^ (e z : ℕ)
  let d : (ZMod p)ˣ → ZMod p := fun z => lam p (e z)
  have hAV : Amat p * V = V * Matrix.diagonal d := by
    ext x z
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [V, d, Matrix.of_apply]
    rw [Amat_eigen p hp _ (e z).isLt x, mul_comm]
  have hVdet : V.det ≠ 0 := by
    have hV : V = (Matrix.vandermonde
        (fun i : Fin (p - 1) => ((e.symm i : (ZMod p)ˣ) : ZMod p))).submatrix e e := by
      ext y z
      simp [V, Matrix.vandermonde_apply]
    rw [hV, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact e.symm.injective (Units.ext hij)
  have hAW : (Amat p).map Polynomial.C * V.map Polynomial.C
      = V.map Polynomial.C * Matrix.diagonal (fun z => Polynomial.C (d z)) := by
    rw [← Matrix.map_mul, hAV, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
  have hW : (V.map Polynomial.C).det ≠ 0 := by
    have h : (V.map Polynomial.C).det = Polynomial.C V.det :=
      (RingHom.map_det (Polynomial.C : ZMod p →+* Polynomial (ZMod p)) V).symm
    rw [h]
    exact (map_ne_zero_iff _ Polynomial.C_injective).2 hVdet
  have hdiag : Matrix.diagonal (fun z => 1 + Polynomial.X * Polynomial.C (d z))
      = 1 + (Polynomial.X : Polynomial (ZMod p)) •
          Matrix.diagonal (fun z => Polynomial.C (d z)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have key : (1 + (Polynomial.X : Polynomial (ZMod p)) • (Amat p).map Polynomial.C)
        * V.map Polynomial.C
      = V.map Polynomial.C
        * Matrix.diagonal (fun z => 1 + Polynomial.X * Polynomial.C (d z)) := by
    rw [hdiag, add_mul, one_mul, Matrix.smul_mul, hAW, mul_add, mul_one, Matrix.mul_smul]
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at hdet
  rw [mul_left_cancel₀ hW hdet, ← prod_one_add_lam p, Finset.prod_range]
  exact Equiv.prod_comp e
    (fun i : Fin (p - 1) => 1 + (Polynomial.X : Polynomial (ZMod p)) * Polynomial.C (lam p i))

theorem sum_det_psub_Amat (hp : p ≠ 2) (k : ℕ) :
    ∑ T ∈ (Finset.univ : Finset (Finset (ZMod p)ˣ)).filter (fun T => T.card = k),
        (psub (Amat p) T).det
      = if k = 0 then 1 else if k = p - 1 then -1 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 := det_one_add_X_smul_Amat p hp
  have h2 : (1 : Matrix (ZMod p)ˣ (ZMod p)ˣ (Polynomial (ZMod p)))
      = Matrix.diagonal (fun _ => 1) := Matrix.diagonal_one.symm
  rw [h2, det_diagonal_add] at h1
  have h3 : ∀ T : Finset (ZMod p)ˣ,
      (∏ _i ∈ Tᶜ, (1 : Polynomial (ZMod p)))
          * (psub ((Polynomial.X : Polynomial (ZMod p)) • (Amat p).map Polynomial.C) T).det
        = Polynomial.C (psub (Amat p) T).det * Polynomial.X ^ T.card := by
    intro T
    rw [prod_const_one, one_mul]
    have h : psub ((Polynomial.X : Polynomial (ZMod p)) • (Amat p).map Polynomial.C) T
        = (Polynomial.X : Polynomial (ZMod p)) • (psub (Amat p) T).map Polynomial.C := by
      ext i j
      simp [psub]
    rw [h, Matrix.det_smul, Fintype.card_coe, mul_comm]
    congr 1
    exact (RingHom.map_det (Polynomial.C : ZMod p →+* Polynomial (ZMod p)) _).symm
  rw [sum_congr rfl (fun T _ => h3 T)] at h1
  have h4 := congrArg (fun q => Polynomial.coeff q k) h1
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X_pow] at h4
  rw [sum_filter]
  have h5 : ∀ T : Finset (ZMod p)ˣ,
      (if T.card = k then (psub (Amat p) T).det else 0)
        = (if k = T.card then (psub (Amat p) T).det else 0) := by
    intro T
    by_cases h : T.card = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [sum_congr rfl (fun T _ => h5 T), h4]
  by_cases hk0 : k = 0
  · have hne : ¬ (k = p - 1) := by omega
    rw [if_pos hk0, if_neg hne, if_pos hk0, sub_zero]
  · rw [if_neg hk0, if_neg hk0, zero_sub]
    by_cases hk1 : k = p - 1
    · rw [if_pos hk1, if_pos hk1]
    · rw [if_neg hk1, if_neg hk1, neg_zero]

end ModP

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- The zero-diagonal Cayley matrix `[(x+y)/(x-y)]` over `ZMod p`. -/
def Rmat : Matrix (ZMod p)ˣ (ZMod p)ˣ (ZMod p) :=
  Matrix.of fun x y => if x = y then 0 else ((x : ZMod p) + (y : ZMod p)) / ((x : ZMod p) - (y : ZMod p))


/-- The published input in the form used: for every even-size set `T` of units,
`per(I + R_T) = (-4)^{|T|/2} det(A_T)`. -/
def SSXHaf : Prop :=
  ∀ T : Finset (ZMod p)ˣ, Even T.card →
    (1 + psub (Rmat p) T).permanent = (-4 : ZMod p) ^ (T.card / 2) * (psub (Amat p) T).det

end ModP

/-! ## WP-C helper lemmas -/

section Helpers

/-- A matrix `N` with `Nᵀ = -N`: `per(-I + N) = (-1)^n per(I + N)`. -/
theorem permanent_neg_one_add_of_transpose_eq_neg {S : Type*} [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (N : Matrix n n S) (hN : Nᵀ = -N) :
    (Matrix.diagonal (fun _ => (-1 : S)) + N).permanent
      = (-1) ^ Fintype.card n * (1 + N).permanent := by
  have key : Matrix.diagonal (fun _ => (-1 : S)) + N = (-1 : S) • (1 + N)ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hN]
    ext i j
    by_cases hij : i = j <;> simp [hij, add_comm]
  rw [key, Matrix.permanent_smul, Matrix.permanent_transpose]

/-- Alternating telescoping sum. -/
theorem sum_neg_one_pow_telescope {S : Type*} [CommRing S] (a : ℕ → S) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : S) ^ k * (a (k + 1) + a k) = a 0 - (-1) ^ n * a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem sum_neg_one_pow_range {S : Type*} [CommRing S] (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : S) ^ k = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even n
    · simp [h, Nat.even_add_one, h.neg_one_pow]
    · simp [h, Nat.even_add_one, (Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem sum_neg_one_pow_odd {S : Type*} [CommRing S] {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.range n, (-1 : S) ^ k = 1 := by
  rw [sum_neg_one_pow_range, if_neg (Nat.not_even_iff_odd.mpr hn)]

end Helpers

section ModP

variable (p : ℕ) [Fact p.Prime]

theorem Rmat_transpose : (Rmat p)ᵀ = -Rmat p := by
  ext x y
  simp only [Rmat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · have hyx : y ≠ x := fun h => hxy h.symm
    rw [if_neg hxy, if_neg hyx, show ((y : ZMod p) - x) = -((x : ZMod p) - y) by ring, div_neg,
      add_comm (y : ZMod p) x]

theorem psub_Rmat_transpose (T : Finset (ZMod p)ˣ) :
    (psub (Rmat p) T)ᵀ = -psub (Rmat p) T := by
  ext i j
  exact congrFun (congrFun (Rmat_transpose p) (i : (ZMod p)ˣ)) (j : (ZMod p)ˣ)

/-- `per(diag(z + c) + R) = ∑_T z^{p-1-|T|} per(c I + R_T)`. -/
theorem permanent_shift_expand (c z : ZMod p) :
    (Matrix.diagonal (fun _ => z + c) + Rmat p).permanent
      = ∑ T : Finset (ZMod p)ˣ,
          z ^ (p - 1 - T.card) * (Matrix.diagonal (fun _ => c) + psub (Rmat p) T).permanent := by
  have h1 : Matrix.diagonal (fun _ : (ZMod p)ˣ => z + c) + Rmat p
      = Matrix.diagonal (fun _ => z) + (Matrix.diagonal (fun _ => c) + Rmat p) := by
    rw [← add_assoc, Matrix.diagonal_add]
  rw [h1, permanent_diagonal_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  · rw [Finset.prod_const, Finset.card_compl, ZMod.card_units]
  · congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (i : (ZMod p)ˣ) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, hne]

theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hprime : p.Prime := Fact.out
  exact hp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2)

theorem permanent_shift_sum (hp : p ≠ 2) (h : SSXHaf p) (z : ZMod p) :
    (Matrix.diagonal (fun _ => z + 1) + Rmat p).permanent
        + (Matrix.diagonal (fun _ => z - 1) + Rmat p).permanent
      = 2 * (z ^ (p - 1) - (-4 : ZMod p) ^ ((p - 1) / 2)) := by
  have hprime : p.Prime := Fact.out
  have hpodd : Odd p := hprime.odd_of_ne_two hp
  have hp1 : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨m, by omega⟩
  have hp3 : 3 ≤ p := by
    have := hprime.two_le
    omega
  -- the coefficient attached to sets of size `k`
  let g : ℕ → ZMod p := fun k => if Even k then 2 * z ^ (p - 1 - k) * (-4) ^ (k / 2) else 0
  have hterm : ∀ T : Finset (ZMod p)ˣ,
      z ^ (p - 1 - T.card) * (Matrix.diagonal (fun _ => (1 : ZMod p)) + psub (Rmat p) T).permanent
        + z ^ (p - 1 - T.card)
            * (Matrix.diagonal (fun _ => (-1 : ZMod p)) + psub (Rmat p) T).permanent
      = g T.card * (psub (Amat p) T).det := by
    intro T
    rw [permanent_neg_one_add_of_transpose_eq_neg _ (psub_Rmat_transpose p T), Fintype.card_coe,
      Matrix.diagonal_one]
    by_cases hT : Even T.card
    · rw [h T hT, hT.neg_one_pow]
      simp only [g, if_pos hT]
      ring
    · rw [(Nat.not_even_iff_odd.mp hT).neg_one_pow]
      simp only [g, if_neg hT]
      ring
  have hmaps : ∀ T ∈ (Finset.univ : Finset (Finset (ZMod p)ˣ)), T.card ∈ Finset.range p := by
    intro T _
    have hle := Finset.card_le_univ T
    rw [ZMod.card_units] at hle
    exact Finset.mem_range.mpr (by omega)
  have hk : ∀ k ∈ Finset.range p,
      ∑ T ∈ (Finset.univ : Finset (Finset (ZMod p)ˣ)).filter (fun T => T.card = k),
          g T.card * (psub (Amat p) T).det
        = (if k = 0 then g 0 else 0) + (if k = p - 1 then -g (p - 1) else 0) := by
    intro k _
    have hrw : ∀ T ∈ (Finset.univ : Finset (Finset (ZMod p)ˣ)).filter (fun T => T.card = k),
        g T.card * (psub (Amat p) T).det = g k * (psub (Amat p) T).det := by
      intro T hT
      rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, sum_det_psub_Amat p hp k]
    by_cases h0 : k = 0
    · have h1 : k ≠ p - 1 := by omega
      rw [if_pos h0, if_pos h0, if_neg h1, h0]
      ring
    · by_cases h1 : k = p - 1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, h1]
        ring
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
        ring
  rw [show z - 1 = z + (-1) by ring, permanent_shift_expand, permanent_shift_expand,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun T _ => hterm T),
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hk, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
    if_pos (Finset.mem_range.mpr (by omega))]
  simp only [g, if_pos hp1, if_pos (show Even 0 from ⟨0, rfl⟩)]
  simp
  ring

/-- `P(z) = per(diag(z) + R)`. -/
def shiftPerm (z : ZMod p) : ZMod p :=
  (Matrix.diagonal (fun _ => z) + Rmat p).permanent

theorem shiftPerm_zero : shiftPerm p 0 = (Rmat p).permanent := by
  simp [shiftPerm]

theorem sun_conj_4_8_i_zmod (hp : p ≠ 2) (h : SSXHaf p) :
    (Rmat p).permanent = 1 - 2 * (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hprime : p.Prime := Fact.out
  have hpodd : Odd p := hprime.odd_of_ne_two hp
  obtain ⟨m, hm⟩ := id hpodd
  have hm' : (p - 1) / 2 = m := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have hshift : ∀ z : ZMod p,
      shiftPerm p (z + 1) + shiftPerm p (z - 1)
        = 2 * (z ^ (p - 1) - (-4 : ZMod p) ^ ((p - 1) / 2)) :=
    fun z => permanent_shift_sum p hp h z
  -- c = (-4)^h = (-1)^h
  have hc : (-4 : ZMod p) ^ ((p - 1) / 2) = (-1) ^ m := by
    rw [hm', show (-4 : ZMod p) = (-1) * 2 ^ 2 by norm_num, mul_pow, ← pow_mul,
      show 2 * m = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h2, mul_one]
  have hstep : ∀ k : ℕ,
      shiftPerm p ((2 * (k + 1) : ℕ) : ZMod p) + shiftPerm p ((2 * k : ℕ) : ZMod p)
        = 2 * (((2 * k + 1 : ℕ) : ZMod p) ^ (p - 1) - (-1) ^ m) := by
    intro k
    have hs := hshift ((2 * k + 1 : ℕ) : ZMod p)
    rw [hc] at hs
    rw [← hs]
    congr 2 <;> push_cast <;> ring
  have hpow : ∀ k ∈ Finset.range p,
      ((2 * k + 1 : ℕ) : ZMod p) ^ (p - 1) = if k = m then 0 else 1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkm : k = m
    · have hp1 : p - 1 ≠ 0 := by
        have := hprime.two_le
        omega
      rw [if_pos hkm, hkm, ← hm, ZMod.natCast_self, zero_pow hp1]
    · rw [if_neg hkm]
      apply ZMod.pow_card_sub_one_eq_one
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h0 (by omega)
      omega
  have htel := sum_neg_one_pow_telescope (fun k : ℕ => shiftPerm p ((2 * k : ℕ) : ZMod p)) p
  have hap : shiftPerm p ((2 * p : ℕ) : ZMod p) = shiftPerm p 0 := by
    congr 1
    push_cast
    rw [ZMod.natCast_self, mul_zero]
  have ha0 : shiftPerm p ((2 * 0 : ℕ) : ZMod p) = shiftPerm p 0 := by
    congr 1
    simp
  beta_reduce at htel
  rw [hpodd.neg_one_pow, hap, ha0] at htel
  have hsum : ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k
        * (shiftPerm p ((2 * (k + 1) : ℕ) : ZMod p) + shiftPerm p ((2 * k : ℕ) : ZMod p))
      = 2 * (1 - 2 * (-1) ^ m) := by
    have hterm : ∀ k ∈ Finset.range p, (-1 : ZMod p) ^ k
          * (shiftPerm p ((2 * (k + 1) : ℕ) : ZMod p) + shiftPerm p ((2 * k : ℕ) : ZMod p))
        = 2 * (1 - (-1) ^ m) * (-1) ^ k - (if k = m then 2 * (-1) ^ m else 0) := by
      intro k hk
      rw [hstep k, hpow k hk]
      by_cases hkm : k = m
      · rw [if_pos hkm, if_pos hkm, hkm]
        ring
      · rw [if_neg hkm, if_neg hkm]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_neg_one_pow_odd hpodd, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    ring
  rw [hsum] at htel
  rw [← shiftPerm_zero, hm']
  have h2P : 2 * shiftPerm p 0 = 2 * (1 - 2 * (-1) ^ m) := by
    rw [htel]
    ring
  exact mul_left_cancel₀ h2 h2P

end ModP

/-! ## WP-D: the published statements, literally, and the reduction of `SSXHaf` to them -/

section Published

variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `∑` over perfect matchings of `∏ (x_i - x_j)^{-2}`, written through fixed-point-free involutions:
each matching `{i,j}` contributes `(x_i-x_j)⁻¹ (x_j-x_i)⁻¹ = -(x_i-x_j)⁻²` to `∏ i, (x i - x (σ i))⁻¹`. -/
noncomputable def pairSum (x : κ → K) : K :=
  (-1) ^ (Fintype.card κ / 2) *
    ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm κ)).filter (fun σ => σ * σ = 1 ∧ ∀ i, σ i ≠ i),
      ∏ i, (x i - x (σ i))⁻¹

/-- `I + [(x_i+x_j)/(x_i-x_j)]`. -/
def cayleyOne (x : κ → K) : Matrix κ κ K :=
  Matrix.of fun i j => if i = j then 1 else (x i + x j) / (x i - x j)

/-- The zero-diagonal Cauchy matrix `[1/(x_i-x_j)]`. -/
def cauchyHollow (x : κ → K) : Matrix κ κ K :=
  Matrix.of fun i j => if i = j then 0 else (x i - x j)⁻¹

end Published

/-- She–Sun–Xia, arXiv:2208.12167, Theorem 1.1, read over the field `K`. -/
def SSX_Theorem_1_1 (K : Type) [Field K] : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x : κ → K), Function.Injective x →
    Even (Fintype.card κ) →
      (cayleyOne x).permanent = (-4 : K) ^ (Fintype.card κ / 2) * (∏ i, x i) * pairSum x

/-- The perfect-matching expansion of the zero-diagonal Cauchy determinant, read over the field `K`.
Source: She–Sun–Xia, arXiv:2208.12167v2, Section 5, a step in the proof of Theorem 1.3(i); it uses the
vanishing of Cauchy-kernel cycle sums (Guo–Li–Tao–Wei, arXiv:2206.02592). -/
def HollowCauchyDet (K : Type) [Field K] : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x : κ → K), Function.Injective x →
    Even (Fintype.card κ) →
      (cauchyHollow x).det = pairSum x

section Final

variable (p : ℕ) [Fact p.Prime]

theorem ssxHaf_of_published (h1 : SSX_Theorem_1_1 (ZMod p)) (h2 : HollowCauchyDet (ZMod p)) :
    SSXHaf p := by
  intro T hT
  let x : {y // y ∈ T} → ZMod p := fun t => ((t : (ZMod p)ˣ) : ZMod p)
  have hx : Function.Injective x := fun a b hab => Subtype.ext (Units.ext hab)
  have hcard : Even (Fintype.card {y // y ∈ T}) := by
    rw [Fintype.card_coe]
    exact hT
  have e1 : 1 + psub (Rmat p) T = cayleyOne x := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [cayleyOne, Rmat]
    · have hne : (i : (ZMod p)ˣ) ≠ j := fun h => hij (Subtype.ext h)
      simp [cayleyOne, Rmat, hij, hne, x]
  have e2 : psub (Amat p) T = Matrix.diagonal x * cauchyHollow x := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      simp [cauchyHollow, Amat]
    · have hne : (i : (ZMod p)ˣ) ≠ j := fun h => hij (Subtype.ext h)
      simp [cauchyHollow, Amat, hij, hne, x, div_eq_mul_inv]
  rw [e1, e2, Matrix.det_mul, Matrix.det_diagonal, h1 _ x hx hcard, h2 _ x hx hcard,
    Fintype.card_coe]
  ring

/-- **Sun's Conjecture 4.8(i)** over `ZMod p`, from the two published identities. -/
theorem sun_conj_4_8_i (hp : p ≠ 2) (h1 : SSX_Theorem_1_1 (ZMod p)) (h2 : HollowCauchyDet (ZMod p)) :
    (Rmat p).permanent = 1 - 2 * (-1 : ZMod p) ^ ((p - 1) / 2) :=
  sun_conj_4_8_i_zmod p hp (ssxHaf_of_published p h1 h2)

end Final

/-! ## 健全性检查 (sanity checks; not part of the main theorem)

The two hypotheses `SSX_Theorem_1_1 K` and `HollowCauchyDet K` are checked in the smallest
non-trivial case `κ = Fin 2`, for every field `K`: the instance of each statement at `κ = Fin 2`
is a theorem. This guards against the hypotheses having been written down as false statements. -/

section Sanity

variable {K : Type*} [Field K]

theorem perm_fin_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

theorem pairSum_fin_two (x : Fin 2 → K) :
    pairSum x = -((x 0 - x 1)⁻¹ * (x 1 - x 0)⁻¹) := by
  have hfilter : ∀ σ : Equiv.Perm (Fin 2),
      (σ * σ = 1 ∧ ∀ i, σ i ≠ i) ↔ σ = Equiv.swap 0 1 := by
    decide
  simp only [pairSum, hfilter]
  simp [Finset.filter_eq', Fin.prod_univ_two, mul_comm]

/-- The body of `HollowCauchyDet K` at `κ = Fin 2`. -/
theorem sanity_hollowCauchyDet_fin_two (x : Fin 2 → K) :
    Function.Injective x → Even (Fintype.card (Fin 2)) →
      (cauchyHollow x).det = pairSum x := by
  intro _ _
  rw [pairSum_fin_two, Matrix.det_fin_two]
  simp [cauchyHollow]

/-- The body of `SSX_Theorem_1_1 K` at `κ = Fin 2`. -/
theorem sanity_ssx_fin_two (x : Fin 2 → K) :
    Function.Injective x → Even (Fintype.card (Fin 2)) →
      (cayleyOne x).permanent = (-4 : K) ^ (Fintype.card (Fin 2) / 2) * (∏ i, x i) * pairSum x := by
  intro hx _
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  rw [pairSum_fin_two, Matrix.permanent, perm_fin_two_univ, Finset.sum_pair (by decide)]
  simp [cayleyOne, Fin.prod_univ_two]
  field_simp
  ring

/-- The form requested: `per(cayleyOne x) = (-4)^1 * (x 0 * x 1) * pairSum x`. -/
theorem sanity_ssx_fin_two' (x : Fin 2 → K) (hx : Function.Injective x) :
    (cayleyOne x).permanent = (-4 : K) ^ 1 * (x 0 * x 1) * pairSum x := by
  have h := sanity_ssx_fin_two x hx (by decide)
  rwa [Fin.prod_univ_two, Fintype.card_fin] at h

end Sanity

/-! ## WP-E: the rational form -/

/-- Sun's sum over derangements of {1,…,n}, as a rational number. Index j : Fin n stands for j+1. -/
def sunSum (n : ℕ) : ℚ :=
  ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ j, τ j ≠ j),
    ∏ j : Fin n, ((((j : ℕ) : ℚ) + 1) + (((τ j : ℕ) : ℚ) + 1)) / ((((j : ℕ) : ℚ) + 1) - (((τ j : ℕ) : ℚ) + 1))

section ClearDenominators

/-- Clearing denominators in `∑ N/D - c`, in any field: the integer
`∑_τ N τ · ∏_{σ ≠ τ} D σ - c · ∏ D` maps to `(∏ D) · (∑ N/D - c)`. -/
theorem cast_clear_denominators {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (N D : ι → ℤ) (c : ℤ) (hD : ∀ τ ∈ s, (D τ : K) ≠ 0) :
    (((∑ τ ∈ s, N τ * ∏ σ ∈ s.erase τ, D σ) - c * ∏ τ ∈ s, D τ : ℤ) : K)
      = (∏ τ ∈ s, (D τ : K)) * (∑ τ ∈ s, (N τ : K) / (D τ : K) - (c : K)) := by
  push_cast
  rw [mul_sub, Finset.mul_sum, mul_comm (c : K)]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [← Finset.mul_prod_erase s (fun σ => (D σ : K)) hτ]
  have hτ0 := hD τ hτ
  field_simp

/-- A sum of fractions `N τ / D τ` of integers with all `D τ` prime to `p`, which equals the
integer `c` in `ZMod p`, is congruent to `c` modulo `p` as a `p`-integral rational number. -/
theorem rat_congr_of_zmod (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (N D : ι → ℤ) (c : ℤ) (hD : ∀ τ ∈ s, ¬ ((p : ℤ) ∣ D τ))
    (h : ∑ τ ∈ s, (N τ : ZMod p) / (D τ : ZMod p) = (c : ZMod p)) :
    ∃ a b : ℤ, ¬ ((p : ℤ) ∣ b) ∧
      ∑ τ ∈ s, (N τ : ℚ) / (D τ : ℚ) - (c : ℚ) = (p : ℚ) * (a : ℚ) / (b : ℚ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hbp : ¬ ((p : ℤ) ∣ ∏ τ ∈ s, D τ) := by
    rw [hpZ.dvd_finsetProd_iff]
    rintro ⟨τ, hτ, hdvd⟩
    exact hD τ hτ hdvd
  have hDz : ∀ τ ∈ s, (D τ : ZMod p) ≠ 0 := fun τ hτ h0 =>
    hD τ hτ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hDq : ∀ τ ∈ s, (D τ : ℚ) ≠ 0 := by
    intro τ hτ h0
    have h00 : D τ = 0 := by exact_mod_cast h0
    exact hD τ hτ (h00 ▸ dvd_zero _)
  have hMz : (((∑ τ ∈ s, N τ * ∏ σ ∈ s.erase τ, D σ) - c * ∏ τ ∈ s, D τ : ℤ) : ZMod p) = 0 := by
    rw [cast_clear_denominators s N D c hDz, h, sub_self, mul_zero]
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hMz
  have hMq := cast_clear_denominators (K := ℚ) s N D c hDq
  rw [ha] at hMq
  refine ⟨a, ∏ τ ∈ s, D τ, hbp, ?_⟩
  have hbq : ((∏ τ ∈ s, D τ : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h00 : ∏ τ ∈ s, D τ = 0 := by exact_mod_cast h0
    exact hbp (h00 ▸ dvd_zero _)
  rw [eq_div_iff hbq, mul_comm]
  push_cast at hMq ⊢
  exact hMq.symm

end ClearDenominators

/-- The numerator `∏_j ((j+1) + (τ j + 1))` of the `τ`-term, as an integer. -/
def sunNum (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℤ :=
  ∏ j : Fin n, ((((j : ℕ) : ℤ) + 1) + (((τ j : ℕ) : ℤ) + 1))

/-- The denominator `∏_j ((j+1) - (τ j + 1))` of the `τ`-term, as an integer. -/
def sunDen (n : ℕ) (τ : Equiv.Perm (Fin n)) : ℤ :=
  ∏ j : Fin n, ((((j : ℕ) : ℤ) + 1) - (((τ j : ℕ) : ℤ) + 1))

theorem sunSum_eq (n : ℕ) :
    sunSum n = ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ j, τ j ≠ j),
      (sunNum n τ : ℚ) / (sunDen n τ : ℚ) := by
  unfold sunSum
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_div_distrib]
  simp [sunNum, sunDen]

section ModP

variable (p : ℕ) [Fact p.Prime]

/-- For a derangement `τ` of `Fin (p-1)`, the denominator is prime to `p`. -/
theorem sunDen_not_dvd (τ : Equiv.Perm (Fin (p - 1))) (hτ : ∀ j, τ j ≠ j) :
    ¬ ((p : ℤ) ∣ sunDen (p - 1) τ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  unfold sunDen
  rw [hpZ.dvd_finsetProd_iff]
  rintro ⟨j, -, hdvd⟩
  have hj := j.isLt
  have hτj := (τ j).isLt
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
  apply hτ j
  apply Fin.ext
  omega

/-- The bijection `j ↦ j + 1` from `Fin (p-1)` to the units of `ZMod p`. -/
theorem exists_fin_equiv_units :
    ∃ e : Fin (p - 1) ≃ (ZMod p)ˣ, ∀ j, ((e j : (ZMod p)ˣ) : ZMod p) = ((j : ℕ) : ZMod p) + 1 := by
  have hne : ∀ j : Fin (p - 1), (((j : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro j h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hj := j.isLt
    have := Nat.le_of_dvd (Nat.succ_pos _) h0
    omega
  let f : Fin (p - 1) → (ZMod p)ˣ := fun j => Units.mk0 (((j : ℕ) + 1 : ℕ) : ZMod p) (hne j)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (((i : ℕ) + 1 : ℕ) : ZMod p) = (((j : ℕ) + 1 : ℕ) : ZMod p) :=
      congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hij
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have hi := i.isLt
    have hj := j.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    apply Fin.ext
    omega
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, ZMod.card_units]⟩
  refine ⟨Equiv.ofBijective f hbij, fun j => ?_⟩
  simp [f]

/-- The permanent of `Rmat p` is the image in `ZMod p` of Sun's sum over derangements. -/
theorem Rmat_permanent_eq :
    (Rmat p).permanent
      = ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).filter (fun τ => ∀ j, τ j ≠ j),
          (sunNum (p - 1) τ : ZMod p) / (sunDen (p - 1) τ : ZMod p) := by
  obtain ⟨e, he⟩ := exists_fin_equiv_units p
  -- reindex the permanent along `e`, using the transpose to get `R (e i) (e (τ i))`
  have h1 : (Rmat p).permanent
      = ∑ τ : Equiv.Perm (Fin (p - 1)), ∏ i, Rmat p (e i) (e (τ i)) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    symm
    refine Fintype.sum_equiv e.permCongr _ _ (fun τ => ?_)
    refine Fintype.prod_equiv e _ _ (fun i => ?_)
    simp [Equiv.permCongr_apply, Matrix.transpose_apply]
  -- non-derangements contribute zero
  have h2 : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))),
      (∏ i, Rmat p (e i) (e (τ i))) ≠ 0 → ∀ j, τ j ≠ j := by
    intro τ _ hne j hj
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [Rmat, hj]
  rw [h1, ← Finset.sum_filter_of_ne h2]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hder : ∀ j, τ j ≠ j := (Finset.mem_filter.mp hτ).2
  have h3 : ∀ i, Rmat p (e i) (e (τ i))
      = ((((i : ℕ) : ZMod p) + 1) + (((τ i : ℕ) : ZMod p) + 1))
          / ((((i : ℕ) : ZMod p) + 1) - (((τ i : ℕ) : ZMod p) + 1)) := by
    intro i
    have hne : e i ≠ e (τ i) := fun h => hder i (e.injective h).symm
    simp only [Rmat, Matrix.of_apply, if_neg hne, he]
  rw [Finset.prod_congr rfl (fun i _ => h3 i), Finset.prod_div_distrib]
  simp [sunNum, sunDen]

end ModP

/-- **Sun's Conjecture 4.8(i)**, rational form: the difference between Sun's sum over the
derangements of `{1,…,p-1}` and `1 - 2·(-1)^((p-1)/2)` is `p·a/b` with `p ∤ b`. -/
theorem sun_conj_4_8_i_rat (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (h1 : SSX_Theorem_1_1 (ZMod p)) (h2 : HollowCauchyDet (ZMod p)) :
    ∃ a b : ℤ, ¬ ((p : ℤ) ∣ b) ∧
      sunSum (p - 1) - (1 - 2 * (-1 : ℚ) ^ ((p - 1) / 2)) = (p : ℚ) * (a : ℚ) / (b : ℚ) := by
  have hz := sun_conj_4_8_i p hp h1 h2
  rw [Rmat_permanent_eq] at hz
  have hc : (1 - 2 * (-1 : ZMod p) ^ ((p - 1) / 2))
      = (((1 - 2 * (-1) ^ ((p - 1) / 2) : ℤ)) : ZMod p) := by
    push_cast
    rfl
  rw [hc] at hz
  obtain ⟨a, b, hb, hab⟩ := rat_congr_of_zmod p _ (sunNum (p - 1)) (sunDen (p - 1)) _
    (fun τ hτ => sunDen_not_dvd p τ (Finset.mem_filter.mp hτ).2) hz
  refine ⟨a, b, hb, ?_⟩
  rw [sunSum_eq, ← hab]
  push_cast
  rfl

/-! ## 健全性检查 (sanity check): the case `p = 3` -/

/-- `n = 2`: the only derangement is the transposition, with term `(1+2)/(1-2) · (2+1)/(2-1) = -9`.
(For `p = 3`: `1 - 2·(-1)^1 = 3 ≡ -9 (mod 3)`.) -/
theorem sunSum_two : sunSum 2 = -9 := by
  have hfilter : (Finset.univ : Finset (Equiv.Perm (Fin 2))).filter (fun τ => ∀ j, τ j ≠ j)
      = {Equiv.swap 0 1} := by
    decide
  rw [sunSum, hfilter, Finset.sum_singleton]
  simp [Fin.prod_univ_two]
  norm_num

end Sun48

#print axioms Sun48.permanent_diagonal_add
#print axioms Sun48.det_diagonal_add
#print axioms Sun48.det_one_add_X_smul_Amat
#print axioms Sun48.sum_det_psub_Amat
#print axioms Sun48.permanent_shift_sum
#print axioms Sun48.sun_conj_4_8_i_zmod
#print axioms Sun48.ssxHaf_of_published
#print axioms Sun48.sun_conj_4_8_i
#print axioms Sun48.sanity_hollowCauchyDet_fin_two
#print axioms Sun48.sanity_ssx_fin_two
#print axioms Sun48.sun_conj_4_8_i_rat
#print axioms Sun48.sunSum_two
