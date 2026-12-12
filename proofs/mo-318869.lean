import OMAStatements.S_mo_318869

namespace OMA.P_mo_318869

open OMA.S_mo_318869

/-! ### Part 1: Product Riemannian Curvature -/

private lemma prodIP_symm {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v : Fin (n₁ + n₂) → ℝ) : prodIP C₁ C₂ u v = prodIP C₁ C₂ v u := by
  dsimp only [prodIP]
  rw [C₁.ip_symm, C₂.ip_symm]

private lemma prodIP_add_left {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u₁ u₂ v : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ (fun i => u₁ i + u₂ i) v = prodIP C₁ C₂ u₁ v + prodIP C₁ C₂ u₂ v := by
  change C₁.ip (fun i => fstVec u₁ i + fstVec u₂ i) (fstVec v) +
      C₂.ip (fun j => sndVec u₁ j + sndVec u₂ j) (sndVec v) =
      (C₁.ip (fstVec u₁) (fstVec v) + C₂.ip (sndVec u₁) (sndVec v)) +
      (C₁.ip (fstVec u₂) (fstVec v) + C₂.ip (sndVec u₂) (sndVec v))
  rw [C₁.ip_add_left, C₂.ip_add_left]
  ring

private lemma prodIP_smul_left {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (c : ℝ) (u v : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ (fun i => c * u i) v = c * prodIP C₁ C₂ u v := by
  change C₁.ip (fun i => c * fstVec u i) (fstVec v) +
      C₂.ip (fun j => c * sndVec u j) (sndVec v) =
      c * (C₁.ip (fstVec u) (fstVec v) + C₂.ip (sndVec u) (sndVec v))
  rw [C₁.ip_smul_left, C₂.ip_smul_left]
  ring

private lemma prodIP_add_right {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v₁ v₂ : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ u (fun i => v₁ i + v₂ i) = prodIP C₁ C₂ u v₁ + prodIP C₁ C₂ u v₂ := by
  rw [prodIP_symm, prodIP_add_left, prodIP_symm, prodIP_symm C₁ C₂ v₂]

private lemma prodIP_smul_right {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (c : ℝ) (u v : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ u (fun i => c * v i) = c * prodIP C₁ C₂ u v := by
  rw [prodIP_symm, prodIP_smul_left, prodIP_symm]

private lemma prodIP_nonneg {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u : Fin (n₁ + n₂) → ℝ) : 0 ≤ prodIP C₁ C₂ u u :=
  add_nonneg (C₁.ip_nonneg _) (C₂.ip_nonneg _)

private lemma prodIP_eq_zero {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u : Fin (n₁ + n₂) → ℝ) (hu : prodIP C₁ C₂ u u = 0) : u = 0 := by
  have h1 : 0 ≤ C₁.ip (fstVec u) (fstVec u) := C₁.ip_nonneg _
  have h2 : 0 ≤ C₂.ip (sndVec u) (sndVec u) := C₂.ip_nonneg _
  dsimp only [prodIP] at hu
  have ⟨h10, h20⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp hu
  have hf : fstVec u = 0 := C₁.ip_eq_zero _ h10
  have hs : sndVec u = 0 := C₂.ip_eq_zero _ h20
  funext i
  by_cases hi : i.val < n₁
  · have := congrFun hf ⟨i.val, hi⟩
    simpa [fstVec] using this
  · have hj : i.val - n₁ < n₂ := by omega
    have hidx : (⟨n₁ + (i.val - n₁), Nat.add_lt_add_left hj n₁⟩ : Fin (n₁ + n₂)) = i := by
      apply Fin.ext; dsimp only; omega
    have := congrFun hs ⟨i.val - n₁, hj⟩
    dsimp only [sndVec] at this
    rw [hidx] at this
    exact this

private lemma prodIP_pos_of_ne_zero {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u : Fin (n₁ + n₂) → ℝ) (hu : u ≠ 0) : 0 < prodIP C₁ C₂ u u := by
  have hge := prodIP_nonneg C₁ C₂ u
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exact absurd (prodIP_eq_zero C₁ C₂ u h0.symm) hu
  · exact hpos

private lemma part1 {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v : Fin (n₁ + n₂) → ℝ) (hlin : ∀ c : ℝ, u ≠ fun i => c * v i) (hv : v ≠ 0) :
    0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 ∧
    prodSecCurv C₁ C₂ u v ≤ 0 := by
  have hvv : 0 < prodIP C₁ C₂ v v := prodIP_pos_of_ne_zero C₁ C₂ v hv
  let c : ℝ := prodIP C₁ C₂ u v / prodIP C₁ C₂ v v
  let w : Fin (n₁ + n₂) → ℝ := fun i => u i + (-c) * v i
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hlin c
    funext i
    have hi := congrFun hw0 i
    dsimp only [w, Pi.zero_apply] at hi
    calc u i = (u i + -c * v i) + c * v i := by ring
      _ = 0 + c * v i := by rw [hi]
      _ = c * v i := by ring
  have hww : 0 < prodIP C₁ C₂ w w := prodIP_pos_of_ne_zero C₁ C₂ w hw_ne
  have hexp : prodIP C₁ C₂ w w =
      prodIP C₁ C₂ u u + (-c) * prodIP C₁ C₂ v u +
      (-c) * (prodIP C₁ C₂ u v + (-c) * prodIP C₁ C₂ v v) := by
    dsimp only [w]
    rw [prodIP_add_left, prodIP_add_right, prodIP_add_right,
      prodIP_smul_left, prodIP_smul_right, prodIP_smul_left, prodIP_smul_right]
    ring
  rw [prodIP_symm C₁ C₂ v u] at hexp
  have hvv_ne : prodIP C₁ C₂ v v ≠ 0 := ne_of_gt hvv
  have hcvv : c * prodIP C₁ C₂ v v = prodIP C₁ C₂ u v := div_mul_cancel₀ _ hvv_ne
  have hmul_eq : prodIP C₁ C₂ w w * prodIP C₁ C₂ v v =
      prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 := by
    calc prodIP C₁ C₂ w w * prodIP C₁ C₂ v v
        = (prodIP C₁ C₂ u u + (-c) * prodIP C₁ C₂ u v +
            (-c) * (prodIP C₁ C₂ u v + (-c) * prodIP C₁ C₂ v v)) * prodIP C₁ C₂ v v := by
          rw [hexp]
      _ = prodIP C₁ C₂ u u * prodIP C₁ C₂ v v -
            2 * (c * prodIP C₁ C₂ v v) * prodIP C₁ C₂ u v +
            (c * prodIP C₁ C₂ v v) ^ 2 := by ring
      _ = prodIP C₁ C₂ u u * prodIP C₁ C₂ v v -
            2 * prodIP C₁ C₂ u v * prodIP C₁ C₂ u v +
            prodIP C₁ C₂ u v ^ 2 := by rw [hcvv]
      _ = prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 := by ring
  have hdenom : 0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 := by
    rw [← hmul_eq]
    exact mul_pos hww hvv
  refine ⟨hdenom, ?_⟩
  dsimp only [prodSecCurv]
  have hnum : prodR C₁ C₂ u v v u ≤ 0 := by
    dsimp only [prodR]
    exact add_nonpos (C₁.R_nonpos _ _) (C₂.R_nonpos _ _)
  exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hdenom)

/-! ### Part 2: Universal Transfer Obstruction -/

private lemma fin_castSucc_ne_last {n : ℕ} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv : i.val = n := congrArg Fin.val h
  exact Nat.ne_of_lt i.isLt hv

private lemma fin_castSucc_inj {n : ℕ} {a b : Fin n} (h : a.castSucc = b.castSucc) : a = b := by
  have hv : a.castSucc.val = b.castSucc.val := congrArg Fin.val h
  exact Fin.ext hv

private def finSum : ∀ {d : ℕ}, (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

private lemma finSum_add {d : ℕ} (f g : Fin d → ℤ) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma finSum_const (d : ℕ) (c : ℤ) :
    finSum (fun _ : Fin d => c) = (d : ℤ) * c := by
  induction d with
  | zero => simp [finSum]
  | succ n ih =>
    dsimp only [finSum]
    rw [ih]
    push_cast
    ring

private lemma finSum_update {d : ℕ} (f : Fin d → ℤ) (j : Fin d) (v : ℤ) :
    finSum (fun i => if i = j then v else f i) + f j = finSum f + v := by
  induction d with
  | zero => exact j.elim0
  | succ n ih =>
    dsimp only [finSum]
    refine Fin.lastCases ?_ ?_ j
    · have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => fin_castSucc_ne_last i
      simp only [hne, ite_false, ite_true]
      ring
    · intro j'
      have hne : Fin.last n ≠ j'.castSucc := (fin_castSucc_ne_last j').symm
      simp only [hne, ite_false]
      have heq : (fun i : Fin n => if i.castSucc = j'.castSucc then v else f i.castSucc) =
          (fun i : Fin n => if i = j' then v else f i.castSucc) := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · have h' : i.castSucc ≠ j'.castSucc := fun hc => h (fin_castSucc_inj hc)
          simp [h, h']
      rw [heq]
      have hstep := ih (fun i => f i.castSucc) j'
      omega

private def swapLast {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = j then Fin.last n else if i = Fin.last n then j else i

private lemma swapLast_invol {n : ℕ} (j i : Fin (n + 1)) :
    swapLast j (swapLast j i) = i := by
  dsimp only [swapLast]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : Fin.last n = i
    · simp [h2]
    · simp [h2]
  · by_cases h2 : i = Fin.last n
    · subst h2
      simp [h1]
    · simp [h1, h2]

private lemma finSum_swapLast {n : ℕ} (j : Fin (n + 1)) (f : Fin (n + 1) → ℤ) :
    finSum (fun i => f (swapLast j i)) = finSum f := by
  refine Fin.lastCases ?_ ?_ j
  · have hid : ∀ i : Fin (n + 1), swapLast (Fin.last n) i = i := by
      intro i
      dsimp only [swapLast]
      by_cases h : i = Fin.last n
      · rw [if_pos h, h]
      · rw [if_neg h, if_neg h]
    simp only [hid]
  · intro j'
    dsimp only [finSum]
    have hlast : swapLast j'.castSucc (Fin.last n) = j'.castSucc := by
      dsimp only [swapLast]
      have hne : Fin.last n ≠ j'.castSucc := (fin_castSucc_ne_last j').symm
      simp [hne]
    rw [hlast]
    have hcast : (fun i : Fin n => f (swapLast j'.castSucc i.castSucc)) =
        (fun i : Fin n => if i = j' then f (Fin.last n) else f i.castSucc) := by
      funext i
      dsimp only [swapLast]
      have hnl : i.castSucc ≠ Fin.last n := fin_castSucc_ne_last i
      by_cases h : i = j'
      · subst h; simp
      · have h' : i.castSucc ≠ j'.castSucc := fun hc => h (fin_castSucc_inj hc)
        simp [h, h', hnl]
    rw [hcast]
    exact finSum_update (fun i => f i.castSucc) j' (f (Fin.last n))

private lemma finSum_comp_bijective {d : ℕ} (σ : Fin d → Fin d) (hσ : Function.Bijective σ)
    (f : Fin d → ℤ) : finSum (fun i => f (σ i)) = finSum f := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rcases hσ.2 (Fin.last n) with ⟨j₀, hj₀⟩
    let τ : Fin (n + 1) → Fin (n + 1) := fun i => σ (swapLast j₀ i)
    have hstep1 : finSum (fun i => f (τ i)) = finSum (fun i => f (σ i)) :=
      finSum_swapLast j₀ (fun i => f (σ i))
    rw [← hstep1]
    have hτ_last : τ (Fin.last n) = Fin.last n := by
      dsimp only [τ, swapLast]
      by_cases h : Fin.last n = j₀
      · rw [if_pos h]
        conv_lhs => rw [h]
        exact hj₀
      · rw [if_neg h, if_pos rfl]; exact hj₀
    have hτ_inj : Function.Injective τ := by
      intro a b hab
      have h1 := hσ.1 hab
      have h2 := congrArg (swapLast j₀) h1
      rwa [swapLast_invol, swapLast_invol] at h2
    have hτ_surj : Function.Surjective τ := by
      intro y
      rcases hσ.2 y with ⟨x, rfl⟩
      exact ⟨swapLast j₀ x, by dsimp only [τ]; rw [swapLast_invol]⟩
    have hτ_lt : ∀ i : Fin n, (τ i.castSucc).val < n := by
      intro i
      have hne : τ i.castSucc ≠ Fin.last n := by
        intro heq
        have := hτ_inj (heq.trans hτ_last.symm)
        exact fin_castSucc_ne_last i this
      have hlt := (τ i.castSucc).isLt
      have hnv : (τ i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let τ' : Fin n → Fin n := fun i => ⟨(τ i.castSucc).val, hτ_lt i⟩
    have hτ'_cast : ∀ i : Fin n, (τ' i).castSucc = τ i.castSucc := fun i => Fin.ext rfl
    have hτ'_bij : Function.Bijective τ' := by
      constructor
      · intro a b hab
        have h1 : τ a.castSucc = τ b.castSucc := by
          rw [← hτ'_cast, ← hτ'_cast, hab]
        exact fin_castSucc_inj (hτ_inj h1)
      · intro y
        rcases hτ_surj y.castSucc with ⟨x, hx⟩
        have hxn : x ≠ Fin.last n := by
          intro hxl
          rw [hxl, hτ_last] at hx
          exact fin_castSucc_ne_last y hx.symm
        have hxlt : x.val < n := by
          have := x.isLt
          have hnv : x.val ≠ n := fun hv => hxn (Fin.ext hv)
          omega
        refine ⟨⟨x.val, hxlt⟩, Fin.ext ?_⟩
        dsimp only [τ']
        have hxe : (⟨x.val, hxlt⟩ : Fin n).castSucc = x := Fin.ext rfl
        rw [hxe, hx]
        rfl
    dsimp only [finSum]
    rw [hτ_last]
    have hfn : (fun i : Fin n => f (τ i.castSucc)) = (fun i : Fin n => f (τ' i).castSucc) := by
      funext i; rw [hτ'_cast]
    rw [hfn, ih τ' hτ'_bij (fun i => f i.castSucc)]

private lemma grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  calc G.inv (G.inv a)
      = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.inv_mul_cancel]
    _ = a := G.one_mul a

private lemma grp_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  calc G.inv (G.mul a b)
      = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
        rw [G.mul_assoc a b, ← G.mul_assoc b (G.inv b), G.mul_inv_cancel, G.one_mul, G.mul_inv_cancel]
    _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
        (G.mul_assoc _ _ _).symm
    _ = G.mul G.one (G.mul (G.inv b) (G.inv a)) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.inv b) (G.inv a) := G.one_mul _

private lemma grp_powNat_central (G : Grp) (z : G.Carrier) (hz : IsCentral G z) (k : ℕ) :
    IsCentral G (powNat G z k) := by
  induction k with
  | zero =>
    intro g; dsimp only [powNat]; rw [G.one_mul, G.mul_one]
  | succ n ih =>
    intro g; dsimp only [powNat]
    rw [G.mul_assoc, hz g, ← G.mul_assoc, ih g, G.mul_assoc]

private lemma grp_hom_one (G : Grp) (Φ : G.Carrier → ℤ)
    (hΦ : ∀ a b, Φ (G.mul a b) = Φ a + Φ b) : Φ G.one = 0 := by
  have h := hΦ G.one G.one
  rw [G.one_mul] at h
  omega

private lemma grp_hom_inv (G : Grp) (Φ : G.Carrier → ℤ)
    (hΦ : ∀ a b, Φ (G.mul a b) = Φ a + Φ b) (a : G.Carrier) : Φ (G.inv a) = -Φ a := by
  have h := hΦ (G.inv a) a
  rw [G.inv_mul_cancel, grp_hom_one G Φ hΦ] at h
  omega

private lemma grp_hom_powNat (G : Grp) (Φ : G.Carrier → ℤ)
    (hΦ : ∀ a b, Φ (G.mul a b) = Φ a + Φ b) (a : G.Carrier) (n : ℕ) :
    Φ (powNat G a n) = (n : ℤ) * Φ a := by
  induction n with
  | zero =>
    dsimp only [powNat]; rw [grp_hom_one G Φ hΦ]; ring
  | succ m ih =>
    dsimp only [powNat]; rw [hΦ, ih]; push_cast; ring

private lemma grp_hom_zpow (G : Grp) (Φ : G.Carrier → ℤ)
    (hΦ : ∀ a b, Φ (G.mul a b) = Φ a + Φ b) (a : G.Carrier) (e : ℤ) :
    Φ (zpow G a e) = e * Φ a := by
  cases e with
  | ofNat n =>
    dsimp only [zpow]; exact grp_hom_powNat G Φ hΦ a n
  | negSucc n =>
    dsimp only [zpow]
    rw [grp_hom_inv G Φ hΦ, grp_hom_powNat G Φ hΦ]
    have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [this]; ring

private lemma grp_hom_commProd (G : Grp) (Φ : G.Carrier → ℤ)
    (hΦ : ∀ a b, Φ (G.mul a b) = Φ a + Φ b) (pairs : List (G.Carrier × G.Carrier)) :
    Φ (commProd G pairs) = 0 := by
  induction pairs with
  | nil => dsimp only [commProd]; exact grp_hom_one G Φ hΦ
  | cons p rest ih =>
    dsimp only [commProd, S_mo_318869.comm]
    rw [hΦ, hΦ, hΦ, hΦ, grp_hom_inv G Φ hΦ, grp_hom_inv G Φ hΦ, ih]
    ring

private lemma part2 (G : Grp) (z : G.Carrier) (e : ℤ) (pairs : List (G.Carrier × G.Carrier))
    (hz : IsCentral G z) (he : e ≠ 0) (hrel : commProd G pairs = zpow G z e) :
    ¬ HasVirtuallySplitCenter G z := by
  rintro ⟨d, H, ⟨hd_pos, t, ht⟩, k, φ, hk_pos, hzk_mem, hφ_mul, hφ_ne⟩
  let σ : G.Carrier → Fin d → Fin d := fun g i => Classical.choose (ht (G.mul (t i) g))
  have hσ_spec : ∀ g i, H.mem (G.mul (G.mul (t i) g) (G.inv (t (σ g i)))) :=
    fun g i => (Classical.choose_spec (ht (G.mul (t i) g))).1
  have hσ_uniq : ∀ g i j, H.mem (G.mul (G.mul (t i) g) (G.inv (t j))) → j = σ g i :=
    fun g i j hj => (Classical.choose_spec (ht (G.mul (t i) g))).2 j hj
  let hVal : G.Carrier → Fin d → G.Carrier :=
    fun g i => G.mul (G.mul (t i) g) (G.inv (t (σ g i)))
  have hσ_mul : ∀ g₁ g₂ i, σ (G.mul g₁ g₂) i = σ g₂ (σ g₁ i) := by
    intro g₁ g₂ i
    symm
    apply hσ_uniq
    have h1 : H.mem (hVal g₁ i) := hσ_spec g₁ i
    have h2 : H.mem (hVal g₂ (σ g₁ i)) := hσ_spec g₂ (σ g₁ i)
    have hprod : G.mul (hVal g₁ i) (hVal g₂ (σ g₁ i)) =
        G.mul (G.mul (t i) (G.mul g₁ g₂)) (G.inv (t (σ g₂ (σ g₁ i)))) := by
      dsimp only [hVal]
      calc G.mul (G.mul (G.mul (t i) g₁) (G.inv (t (σ g₁ i))))
            (G.mul (G.mul (t (σ g₁ i)) g₂) (G.inv (t (σ g₂ (σ g₁ i)))))
          = G.mul (G.mul (G.mul (t i) g₁)
              (G.mul (G.inv (t (σ g₁ i))) (G.mul (t (σ g₁ i)) g₂)))
              (G.inv (t (σ g₂ (σ g₁ i)))) := by
            simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.mul (t i) g₁) g₂) (G.inv (t (σ g₂ (σ g₁ i)))) := by
            rw [← G.mul_assoc (G.inv (t (σ g₁ i))), G.inv_mul_cancel, G.one_mul]
        _ = G.mul (G.mul (t i) (G.mul g₁ g₂)) (G.inv (t (σ g₂ (σ g₁ i)))) := by
            rw [G.mul_assoc (t i)]
    rw [← hprod]
    exact H.mul_mem h1 h2
  have hσ_one : ∀ i, σ G.one i = i := by
    intro i
    symm
    apply hσ_uniq
    rw [G.mul_one, G.mul_inv_cancel]
    exact H.one_mem
  have hσ_bij : ∀ g, Function.Bijective (σ g) := by
    intro g
    constructor
    · intro i j hij
      have h1 : σ (G.inv g) (σ g i) = i := by
        rw [← hσ_mul, G.mul_inv_cancel, hσ_one]
      have h2 : σ (G.inv g) (σ g j) = j := by
        rw [← hσ_mul, G.mul_inv_cancel, hσ_one]
      rw [← h1, ← h2, hij]
    · intro j
      refine ⟨σ (G.inv g) j, ?_⟩
      rw [← hσ_mul, G.inv_mul_cancel, hσ_one]
  have hhVal_mul : ∀ g₁ g₂ i, hVal (G.mul g₁ g₂) i = G.mul (hVal g₁ i) (hVal g₂ (σ g₁ i)) := by
    intro g₁ g₂ i
    dsimp only [hVal]
    rw [hσ_mul]
    calc G.mul (G.mul (t i) (G.mul g₁ g₂)) (G.inv (t (σ g₂ (σ g₁ i))))
        = G.mul (G.mul (G.mul (t i) g₁) g₂) (G.inv (t (σ g₂ (σ g₁ i)))) := by
          rw [← G.mul_assoc (t i)]
      _ = G.mul (G.mul (G.mul (t i) g₁)
            (G.mul (G.inv (t (σ g₁ i))) (G.mul (t (σ g₁ i)) g₂)))
            (G.inv (t (σ g₂ (σ g₁ i)))) := by
          rw [← G.mul_assoc (G.inv (t (σ g₁ i))), G.inv_mul_cancel, G.one_mul]
      _ = G.mul (G.mul (G.mul (t i) g₁) (G.inv (t (σ g₁ i))))
            (G.mul (G.mul (t (σ g₁ i)) g₂) (G.inv (t (σ g₂ (σ g₁ i))))) := by
          simp only [G.mul_assoc]
  let Φ : G.Carrier → ℤ := fun g => finSum (fun i => φ (hVal g i))
  have hΦ_mul : ∀ g₁ g₂, Φ (G.mul g₁ g₂) = Φ g₁ + Φ g₂ := by
    intro g₁ g₂
    dsimp only [Φ]
    have hstep : (fun i => φ (hVal (G.mul g₁ g₂) i)) =
        (fun i => φ (hVal g₁ i) + φ (hVal g₂ (σ g₁ i))) := by
      funext i
      rw [hhVal_mul, hφ_mul _ _ (hσ_spec g₁ i) (hσ_spec g₂ (σ g₁ i))]
    rw [hstep, finSum_add, finSum_comp_bijective (σ g₁) (hσ_bij g₁) (fun i => φ (hVal g₂ i))]
  -- Transfer vanishes on z^e = commProd pairs
  have hΦ_ze : Φ (zpow G z e) = 0 := by
    rw [← hrel]
    exact grp_hom_commProd G Φ hΦ_mul pairs
  rw [grp_hom_zpow G Φ hΦ_mul] at hΦ_ze
  have hΦ_z : Φ z = 0 := by
    rcases Int.mul_eq_zero.mp hΦ_ze with h | h
    · exact absurd h he
    · exact h
  -- Evaluate transfer on central element z^k ∈ H
  have hzk_cent : IsCentral G (powNat G z k) := grp_powNat_central G z hz k
  have hσ_zk : ∀ i, σ (powNat G z k) i = i := by
    intro i
    symm
    apply hσ_uniq
    rw [← hzk_cent (t i), G.mul_assoc, G.mul_inv_cancel, G.mul_one]
    exact hzk_mem
  have hhVal_zk : ∀ i, hVal (powNat G z k) i = powNat G z k := by
    intro i
    dsimp only [hVal]
    rw [hσ_zk i, ← hzk_cent (t i), G.mul_assoc, G.mul_inv_cancel, G.mul_one]
  have hΦ_zk1 : Φ (powNat G z k) = (d : ℤ) * φ (powNat G z k) := by
    dsimp only [Φ]
    simp only [hhVal_zk]
    exact finSum_const d (φ (powNat G z k))
  have hΦ_zk2 : Φ (powNat G z k) = 0 := by
    rw [grp_hom_powNat G Φ hΦ_mul, hΦ_z, mul_zero]
  rw [hΦ_zk2] at hΦ_zk1
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hΦ_zk1.symm with h | h
  · exact absurd h hd_ne
  · exact hφ_ne h

/-! ### Part 3: Circle Bundles over Surfaces (Exact Dichotomy e = 0) -/

private lemma surfaceCircle_powNat_fiber (g : ℕ) (hg : 0 < g) (e : ℤ) (n : ℕ) :
    powNat (surfaceCircleGrp g hg e) (fiberGen g) n = (fun _ => (0, 0), (n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [powNat]
    rw [ih]
    dsimp only [surfaceCircleGrp, fiberGen]
    apply Prod.ext
    · funext i; rfl
    · push_cast; ring

private lemma surfaceCircle_zpow_fiber (g : ℕ) (hg : 0 < g) (e : ℤ) (k : ℤ) :
    zpow (surfaceCircleGrp g hg e) (fiberGen g) k = (fun _ => (0, 0), k) := by
  cases k with
  | ofNat n =>
    dsimp only [zpow]; exact surfaceCircle_powNat_fiber g hg e n
  | negSucc n =>
    dsimp only [zpow]
    rw [surfaceCircle_powNat_fiber g hg e (n + 1)]
    dsimp only [surfaceCircleGrp]
    apply Prod.ext
    · funext i; rfl
    · have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this]; ring

private lemma commProd_replicate_one (G : Grp) (n : ℕ) :
    commProd G (List.replicate n (G.one, G.one)) = G.one := by
  have hinv1 : G.inv G.one = G.one := by
    rw [← G.mul_one (G.inv G.one), G.inv_mul_cancel]
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [List.replicate, commProd, S_mo_318869.comm]
    rw [ih, G.mul_one, G.one_mul, hinv1, G.one_mul, G.one_mul]

private lemma part3 (g : ℕ) (hg : 0 < g) (e : ℤ) :
    IsCentral (surfaceCircleGrp g hg e) (fiberGen g) ∧
    (∀ k : ℤ, k ≠ 0 → zpow (surfaceCircleGrp g hg e) (fiberGen g) k ≠ (surfaceCircleGrp g hg e).one) ∧
    (∃ pairs : List ((surfaceCircleGrp g hg e).Carrier × (surfaceCircleGrp g hg e).Carrier),
      pairs.length = g ∧
      commProd (surfaceCircleGrp g hg e) pairs = zpow (surfaceCircleGrp g hg e) (fiberGen g) e) ∧
    (HasVirtuallySplitCenter (surfaceCircleGrp g hg e) (fiberGen g) ↔ e = 0) := by
  let G := surfaceCircleGrp g hg e
  let z := fiberGen g
  have hcent : IsCentral G z := by
    intro x
    dsimp only [G, z, surfaceCircleGrp, fiberGen]
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  have hinf : ∀ k : ℤ, k ≠ 0 → zpow G z k ≠ G.one := by
    intro k hk heq
    rw [surfaceCircle_zpow_fiber] at heq
    have h2 := congrArg Prod.snd heq
    exact hk h2
  let a₀ : G.Carrier := (fun i => if i = ⟨0, hg⟩ then (1, 0) else (0, 0), 0)
  let b₀ : G.Carrier := (fun i => if i = ⟨0, hg⟩ then (0, 1) else (0, 0), 0)
  have hcomm0 : S_mo_318869.comm G a₀ b₀ = zpow G z e := by
    rw [surfaceCircle_zpow_fiber]
    dsimp only [S_mo_318869.comm, G, surfaceCircleGrp, a₀, b₀]
    apply Prod.ext
    · funext i
      by_cases hi : i = ⟨0, hg⟩
      · subst hi; simp
      · simp [hi]
    · simp
  let pairs : List (G.Carrier × G.Carrier) :=
    (a₀, b₀) :: List.replicate (g - 1) (G.one, G.one)
  have hpairs_len : pairs.length = g := by
    dsimp only [pairs]
    simp only [List.length_cons, List.length_replicate]
    omega
  have hpairs_eq : commProd G pairs = zpow G z e := by
    dsimp only [pairs, commProd]
    rw [commProd_replicate_one, G.mul_one, hcomm0]
  refine ⟨hcent, hinf, ⟨pairs, hpairs_len, hpairs_eq⟩, ?_⟩
  constructor
  · intro hsplit
    by_contra he
    exact part2 G z e pairs hcent he hpairs_eq hsplit
  · intro he0
    subst he0
    let Hall : Subgrp (surfaceCircleGrp g hg 0) :=
      { mem := fun _ => True
        one_mem := trivial
        mul_mem := fun _ _ => trivial
        inv_mem := fun _ => trivial }
    refine ⟨1, Hall, ⟨Nat.zero_lt_one, fun _ => (surfaceCircleGrp g hg 0).one, ?_⟩,
      1, fun x => x.2, Nat.zero_lt_one, trivial, ?_, ?_⟩
    · intro x
      refine ⟨⟨0, Nat.zero_lt_one⟩, trivial, fun j _ => Fin.ext (by omega)⟩
    · intro a b _ _
      dsimp only [surfaceCircleGrp]
      ring
    · rw [surfaceCircle_powNat_fiber]
      exact Int.one_ne_zero

/-! ### Part 4: Torus Bundles over S¹ (Sol 3-Manifold vs Flat Monodromy) -/

private lemma SL2Z_ext {A B : SL2Z}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp_all

private lemma SL2Z_mul_assoc (A B C : SL2Z) :
    SL2Z.mul (SL2Z.mul A B) C = SL2Z.mul A (SL2Z.mul B C) := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul] <;> ring

private lemma SL2Z_one_mul (A : SL2Z) : SL2Z.mul SL2Z.one A = A := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.one] <;> ring

private lemma SL2Z_mul_one (A : SL2Z) : SL2Z.mul A SL2Z.one = A := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.one] <;> ring

private lemma SL2Z_inv_mul_cancel (A : SL2Z) : SL2Z.mul (SL2Z.inv A) A = SL2Z.one := by
  have h := A.det_eq
  apply SL2Z_ext
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]
    calc A.d * A.a + -A.b * A.c = A.a * A.d - A.b * A.c := by ring
      _ = 1 := h
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]
    calc -A.c * A.b + A.a * A.d = A.a * A.d - A.b * A.c := by ring
      _ = 1 := h

private lemma SL2Z_mul_inv_cancel (A : SL2Z) : SL2Z.mul A (SL2Z.inv A) = SL2Z.one := by
  have h := A.det_eq
  apply SL2Z_ext
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]
    calc A.a * A.d + A.b * -A.c = A.a * A.d - A.b * A.c := by ring
      _ = 1 := h
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring
  · dsimp only [SL2Z.mul, SL2Z.inv, SL2Z.one]
    calc A.c * -A.b + A.d * A.a = A.a * A.d - A.b * A.c := by ring
      _ = 1 := h

private lemma SL2Z_inv_inv (A : SL2Z) : SL2Z.inv (SL2Z.inv A) = A := by
  apply SL2Z_ext <;> dsimp only [SL2Z.inv] <;> ring

private lemma SL2Z_inv_mul (A B : SL2Z) :
    SL2Z.inv (SL2Z.mul A B) = SL2Z.mul (SL2Z.inv B) (SL2Z.inv A) := by
  apply SL2Z_ext <;> dsimp only [SL2Z.mul, SL2Z.inv] <;> ring

private lemma SL2Z_powNat_add (A : SL2Z) (m n : ℕ) :
    SL2Z.powNat A (m + n) = SL2Z.mul (SL2Z.powNat A m) (SL2Z.powNat A n) := by
  induction n with
  | zero => dsimp only [SL2Z.powNat]; rw [Nat.add_zero, SL2Z_mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc]
    dsimp only [SL2Z.powNat]
    rw [ih, SL2Z_mul_assoc]

private lemma SL2Z_powNat_comm (A : SL2Z) (m n : ℕ) :
    SL2Z.mul (SL2Z.powNat A m) (SL2Z.powNat A n) =
    SL2Z.mul (SL2Z.powNat A n) (SL2Z.powNat A m) := by
  rw [← SL2Z_powNat_add, Nat.add_comm, SL2Z_powNat_add]

private lemma SL2Z_zpow_neg (A : SL2Z) (k : ℤ) :
    SL2Z.zpow A (-k) = SL2Z.inv (SL2Z.zpow A k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change SL2Z.one = SL2Z.inv SL2Z.one
      apply SL2Z_ext <;> decide
    | succ m =>
      rfl
  | negSucc n =>
    change SL2Z.powNat A (n + 1) = SL2Z.inv (SL2Z.inv (SL2Z.powNat A (n + 1)))
    exact (SL2Z_inv_inv _).symm

private lemma SL2Z_zpow_ofNat_add_neg (A : SL2Z) (m n : ℕ) :
    SL2Z.zpow A ((m : ℤ) - (n : ℤ)) =
    SL2Z.mul (SL2Z.powNat A m) (SL2Z.inv (SL2Z.powNat A n)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hsub : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := by omega
    rw [hsub]
    change SL2Z.powNat A (m - n) = SL2Z.mul (SL2Z.powNat A m) (SL2Z.inv (SL2Z.powNat A n))
    conv_rhs => rw [hm]
    rw [SL2Z_powNat_add, SL2Z_mul_assoc, SL2Z_mul_inv_cancel, SL2Z_mul_one]
  · have hn : n = m + (n - m) := by omega
    have hsub : (m : ℤ) - (n : ℤ) = -((n - m : ℕ) : ℤ) := by omega
    rw [hsub, SL2Z_zpow_neg]
    change SL2Z.inv (SL2Z.powNat A (n - m)) =
      SL2Z.mul (SL2Z.powNat A m) (SL2Z.inv (SL2Z.powNat A n))
    calc SL2Z.inv (SL2Z.powNat A (n - m))
        = SL2Z.mul (SL2Z.powNat A m)
            (SL2Z.mul (SL2Z.inv (SL2Z.powNat A m)) (SL2Z.inv (SL2Z.powNat A (n - m)))) := by
          rw [← SL2Z_mul_assoc, SL2Z_mul_inv_cancel, SL2Z_one_mul]
      _ = SL2Z.mul (SL2Z.powNat A m)
            (SL2Z.inv (SL2Z.mul (SL2Z.powNat A (n - m)) (SL2Z.powNat A m))) := by
          rw [SL2Z_inv_mul]
      _ = SL2Z.mul (SL2Z.powNat A m)
            (SL2Z.inv (SL2Z.mul (SL2Z.powNat A m) (SL2Z.powNat A (n - m)))) := by
          rw [SL2Z_powNat_comm]
      _ = SL2Z.mul (SL2Z.powNat A m) (SL2Z.inv (SL2Z.powNat A (m + (n - m)))) := by
          rw [SL2Z_powNat_add]
      _ = SL2Z.mul (SL2Z.powNat A m) (SL2Z.inv (SL2Z.powNat A n)) := by
          rw [← hn]

private lemma SL2Z_zpow_add (A : SL2Z) (k l : ℤ) :
    SL2Z.zpow A (k + l) = SL2Z.mul (SL2Z.zpow A k) (SL2Z.zpow A l) := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact SL2Z_powNat_add A m n
    | negSucc n =>
      have h1 : Int.ofNat m + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        change (m : ℤ) + -((n + 1 : ℕ) : ℤ) = (m : ℤ) - ((n + 1 : ℕ) : ℤ); ring
      rw [h1]
      exact SL2Z_zpow_ofNat_add_neg A m (n + 1)
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h1 : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        change -((m + 1 : ℕ) : ℤ) + (n : ℤ) = (n : ℤ) - ((m + 1 : ℕ) : ℤ); ring
      rw [h1, SL2Z_zpow_ofNat_add_neg A n (m + 1)]
      dsimp only [SL2Z.zpow]
      calc SL2Z.mul (SL2Z.powNat A n) (SL2Z.inv (SL2Z.powNat A (m + 1)))
          = SL2Z.mul (SL2Z.inv (SL2Z.powNat A (m + 1)))
              (SL2Z.mul (SL2Z.powNat A (m + 1))
                (SL2Z.mul (SL2Z.powNat A n) (SL2Z.inv (SL2Z.powNat A (m + 1))))) := by
            rw [← SL2Z_mul_assoc, SL2Z_inv_mul_cancel, SL2Z_one_mul]
        _ = SL2Z.mul (SL2Z.inv (SL2Z.powNat A (m + 1)))
              (SL2Z.mul (SL2Z.mul (SL2Z.powNat A (m + 1)) (SL2Z.powNat A n))
                (SL2Z.inv (SL2Z.powNat A (m + 1)))) := by
            rw [SL2Z_mul_assoc (SL2Z.powNat A (m + 1))]
        _ = SL2Z.mul (SL2Z.inv (SL2Z.powNat A (m + 1)))
              (SL2Z.mul (SL2Z.mul (SL2Z.powNat A n) (SL2Z.powNat A (m + 1)))
                (SL2Z.inv (SL2Z.powNat A (m + 1)))) := by
            rw [SL2Z_powNat_comm]
        _ = SL2Z.mul (SL2Z.inv (SL2Z.powNat A (m + 1))) (SL2Z.powNat A n) := by
            rw [SL2Z_mul_assoc, SL2Z_mul_inv_cancel, SL2Z_mul_one]
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      dsimp only [SL2Z.zpow]
      have h2 : m + n + 1 + 1 = (n + 1) + (m + 1) := by omega
      rw [h2, SL2Z_powNat_add, SL2Z_inv_mul]

private lemma SL2Z_act_one (v : ℤ × ℤ) : SL2Z.act SL2Z.one v = v := by
  apply Prod.ext <;> dsimp only [SL2Z.act, SL2Z.one] <;> ring

private lemma SL2Z_act_mul (A B : SL2Z) (v : ℤ × ℤ) :
    SL2Z.act (SL2Z.mul A B) v = SL2Z.act A (SL2Z.act B v) := by
  apply Prod.ext <;> dsimp only [SL2Z.act, SL2Z.mul] <;> ring

private lemma SL2Z_act_add (A : SL2Z) (u v : ℤ × ℤ) :
    SL2Z.act A (u.1 + v.1, u.2 + v.2) =
    ((SL2Z.act A u).1 + (SL2Z.act A v).1, (SL2Z.act A u).2 + (SL2Z.act A v).2) := by
  apply Prod.ext <;> dsimp only [SL2Z.act] <;> ring

private lemma SL2Z_act_zero (A : SL2Z) : SL2Z.act A (0, 0) = (0, 0) := by
  apply Prod.ext <;> dsimp only [SL2Z.act] <;> ring

private lemma SL2Z_act_neg (A : SL2Z) (v : ℤ × ℤ) :
    SL2Z.act A (-v.1, -v.2) = (-(SL2Z.act A v).1, -(SL2Z.act A v).2) := by
  apply Prod.ext <;> dsimp only [SL2Z.act] <;> ring

private def torusBundleGrp (A : SL2Z) : Grp where
  Carrier := torusBundleCarrier
  mul := torusBundleMul A
  one := ((0, 0), 0)
  inv := torusBundleInv A
  mul_assoc := fun x y z => by
    dsimp only [torusBundleMul]
    rw [SL2Z_zpow_add, SL2Z_act_add, SL2Z_act_mul]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · ring
  one_mul := fun x => by
    dsimp only [torusBundleMul]
    change ((0 + (SL2Z.act SL2Z.one x.1).1, 0 + (SL2Z.act SL2Z.one x.1).2), 0 + x.2) = x
    rw [SL2Z_act_one]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · ring
  mul_one := fun x => by
    dsimp only [torusBundleMul]
    rw [SL2Z_act_zero]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · ring
  inv_mul_cancel := fun x => by
    dsimp only [torusBundleMul, torusBundleInv]
    have hact : SL2Z.act (SL2Z.zpow A (-x.2)) (-x.1.1, -x.1.2) =
        (-(SL2Z.act (SL2Z.zpow A (-x.2)) x.1).1, -(SL2Z.act (SL2Z.zpow A (-x.2)) x.1).2) :=
      SL2Z_act_neg _ _
    rw [hact]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · ring
  mul_inv_cancel := fun x => by
    dsimp only [torusBundleMul, torusBundleInv]
    rw [← SL2Z_act_mul, ← SL2Z_zpow_add]
    have h0 : x.2 + -x.2 = 0 := by ring
    rw [h0]
    change ((x.1.1 + (SL2Z.act SL2Z.one (-x.1.1, -x.1.2)).1,
             x.1.2 + (SL2Z.act SL2Z.one (-x.1.1, -x.1.2)).2), 0) = ((0, 0), 0)
    rw [SL2Z_act_one]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · rfl

private lemma pigeonhole_fin : ∀ (d : ℕ) (f : Fin (d + 1) → Fin d),
    ∃ i j : Fin (d + 1), i.val < j.val ∧ f i = f j
  | 0, f => (f ⟨0, Nat.zero_lt_one⟩).elim0
  | n + 1, f => by
    by_cases hlast : ∃ i : Fin (n + 1), f i.castSucc = f (Fin.last (n + 1))
    · rcases hlast with ⟨i, hi⟩
      exact ⟨i.castSucc, Fin.last (n + 1), i.isLt, hi⟩
    · by_cases hhit : ∃ i : Fin (n + 1), f i.castSucc = Fin.last n
      · rcases hhit with ⟨i₀, hi₀⟩
        by_cases hhit2 : ∃ j : Fin (n + 1), j ≠ i₀ ∧ f j.castSucc = Fin.last n
        · rcases hhit2 with ⟨j₀, hjne, hj₀⟩
          by_cases hlt : i₀.val < j₀.val
          · exact ⟨i₀.castSucc, j₀.castSucc, hlt, hi₀.trans hj₀.symm⟩
          · have hgt : j₀.val < i₀.val := by
              have : j₀.val ≠ i₀.val := fun hv => hjne (Fin.ext hv)
              omega
            exact ⟨j₀.castSucc, i₀.castSucc, hgt, hj₀.trans hi₀.symm⟩
        · let gIdx : Fin (n + 1) → Fin (n + 2) := fun k =>
            if k = i₀ then Fin.last (n + 1) else k.castSucc
          have hg_lt : ∀ k : Fin (n + 1), (f (gIdx k)).val < n := by
            intro k
            have hne : f (gIdx k) ≠ Fin.last n := by
              dsimp only [gIdx]
              split_ifs with hk
              · intro heq
                exact hlast ⟨i₀, hi₀.trans heq.symm⟩
              · intro heq
                exact hhit2 ⟨k, hk, heq⟩
            have hlt := (f (gIdx k)).isLt
            have hnv : (f (gIdx k)).val ≠ n := fun hv => hne (Fin.ext hv)
            omega
          let g : Fin (n + 1) → Fin n := fun k => ⟨(f (gIdx k)).val, hg_lt k⟩
          rcases pigeonhole_fin n g with ⟨a, b, hab, hgab⟩
          have hval : (g a).val = (g b).val := congrArg Fin.val hgab
          have hfeq : f (gIdx a) = f (gIdx b) := Fin.ext hval
          have hne_ab : gIdx a ≠ gIdx b := by
            dsimp only [gIdx]
            split_ifs with ha hb hb
            · subst ha; subst hb; omega
            · exact (fin_castSucc_ne_last b).symm
            · exact fin_castSucc_ne_last a
            · intro h; have := fin_castSucc_inj h; subst this; omega
          by_cases hlt : (gIdx a).val < (gIdx b).val
          · exact ⟨gIdx a, gIdx b, hlt, hfeq⟩
          · have hgt : (gIdx b).val < (gIdx a).val := by
              have : (gIdx b).val ≠ (gIdx a).val := fun hv => hne_ab (Fin.ext hv.symm)
              omega
            exact ⟨gIdx b, gIdx a, hgt, hfeq.symm⟩
      · have hlt_all : ∀ i : Fin (n + 1), (f i.castSucc).val < n := by
          intro i
          have hne : f i.castSucc ≠ Fin.last n := fun heq => hhit ⟨i, heq⟩
          have hlt := (f i.castSucc).isLt
          have hnv : (f i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
          omega
        let g : Fin (n + 1) → Fin n := fun i => ⟨(f i.castSucc).val, hlt_all i⟩
        rcases pigeonhole_fin n g with ⟨a, b, hab, hgab⟩
        have hval : (g a).val = (g b).val := congrArg Fin.val hgab
        exact ⟨a.castSucc, b.castSucc, hab, Fin.ext hval⟩

private lemma grp_powNat_add (G : Grp) (g : G.Carrier) (m n : ℕ) :
    powNat G g (m + n) = G.mul (powNat G g m) (powNat G g n) := by
  induction n with
  | zero => dsimp only [powNat]; rw [Nat.add_zero, G.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc]
    dsimp only [powNat]
    rw [ih, G.mul_assoc]

private lemma exists_pow_mem_of_finiteIndex (G : Grp) (H : Subgrp G) (d : ℕ)
    (hfi : HasFiniteIndex G H d) (g : G.Carrier) :
    ∃ k : ℕ, 0 < k ∧ H.mem (powNat G g k) := by
  rcases hfi with ⟨_, t, ht⟩
  let c : Fin (d + 1) → Fin d := fun m => Classical.choose (ht (powNat G g m.val))
  have hc : ∀ m : Fin (d + 1), H.mem (G.mul (powNat G g m.val) (G.inv (t (c m)))) :=
    fun m => (Classical.choose_spec (ht (powNat G g m.val))).1
  rcases pigeonhole_fin d c with ⟨i, j, hij, hcij⟩
  refine ⟨j.val - i.val, by omega, ?_⟩
  have hi := hc i
  have hj := hc j
  rw [hcij] at hi
  have hmem := H.mul_mem hj (H.inv_mem hi)
  have heq : G.mul (G.mul (powNat G g j.val) (G.inv (t (c j))))
      (G.inv (G.mul (powNat G g i.val) (G.inv (t (c j))))) =
      powNat G g (j.val - i.val) := by
    rw [grp_inv_mul, grp_inv_inv]
    calc G.mul (G.mul (powNat G g j.val) (G.inv (t (c j))))
          (G.mul (t (c j)) (G.inv (powNat G g i.val)))
        = G.mul (G.mul (powNat G g j.val) (G.mul (G.inv (t (c j))) (t (c j))))
            (G.inv (powNat G g i.val)) := by simp only [G.mul_assoc]
      _ = G.mul (powNat G g j.val) (G.inv (powNat G g i.val)) := by
          rw [G.inv_mul_cancel, G.mul_one]
      _ = G.mul (powNat G g ((j.val - i.val) + i.val)) (G.inv (powNat G g i.val)) := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hij)]
      _ = G.mul (G.mul (powNat G g (j.val - i.val)) (powNat G g i.val))
            (G.inv (powNat G g i.val)) := by rw [grp_powNat_add]
      _ = powNat G g (j.val - i.val) := by
          rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one]
  rwa [heq] at hmem

private lemma catMap_powNat_pos (k : ℕ) (hk : 0 < k) :
    1 ≤ (SL2Z.powNat catMap k).a ∧ 1 ≤ (SL2Z.powNat catMap k).b ∧
    1 ≤ (SL2Z.powNat catMap k).c ∧ 1 ≤ (SL2Z.powNat catMap k).d := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [SL2Z.powNat, SL2Z.mul, SL2Z.one, catMap]
      omega
    | succ r =>
      have ⟨ha, hb, hc, hd⟩ := ih (Nat.succ_pos r)
      change 1 ≤ (SL2Z.mul (SL2Z.powNat catMap (r + 1)) catMap).a ∧
        1 ≤ (SL2Z.mul (SL2Z.powNat catMap (r + 1)) catMap).b ∧
        1 ≤ (SL2Z.mul (SL2Z.powNat catMap (r + 1)) catMap).c ∧
        1 ≤ (SL2Z.mul (SL2Z.powNat catMap (r + 1)) catMap).d
      revert ha hb hc hd
      generalize SL2Z.powNat catMap (r + 1) = M
      intro ha hb hc hd
      dsimp only [SL2Z.mul, catMap]
      omega

private lemma torusBundle_powNat_t (A : SL2Z) (k : ℕ) :
    powNat (torusBundleGrp A) ((0, 0), 1) k = ((0, 0), (k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [powNat]
    rw [ih]
    dsimp only [torusBundleGrp, torusBundleMul]
    rw [SL2Z_act_zero]
    apply Prod.ext
    · rfl
    · push_cast; ring

private lemma torusBundle_powNat_e1 (A : SL2Z) (m : ℕ) :
    powNat (torusBundleGrp A) ((1, 0), 0) m = (((m : ℤ), 0), 0) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp only [powNat]
    rw [ih]
    dsimp only [torusBundleGrp, torusBundleMul]
    change (((r : ℤ) + (SL2Z.act SL2Z.one (1, 0)).1,
             0 + (SL2Z.act SL2Z.one (1, 0)).2), 0 + 0) = ((((r + 1 : ℕ) : ℤ), 0), 0)
    rw [SL2Z_act_one]
    apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> [push_cast; skip] <;> ring
    · ring

private lemma SL2Z_zpow_one (k : ℤ) : SL2Z.zpow SL2Z.one k = SL2Z.one := by
  have hpow : ∀ n : ℕ, SL2Z.powNat SL2Z.one n = SL2Z.one := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => dsimp only [SL2Z.powNat]; rw [ih, SL2Z_mul_one]
  cases k with
  | ofNat n => exact hpow n
  | negSucc n =>
    dsimp only [SL2Z.zpow]
    rw [hpow (n + 1)]
    apply SL2Z_ext <;> decide

private lemma SL2Z_powNat_negOne_even (n : ℕ) : SL2Z.powNat SL2Z.negOne (2 * n) = SL2Z.one := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, SL2Z_powNat_add, ih, SL2Z_one_mul]
    apply SL2Z_ext <;> decide

private lemma SL2Z_zpow_negOne_even (k : ℤ) (hk : k % 2 = 0) :
    SL2Z.zpow SL2Z.negOne k = SL2Z.one := by
  cases k with
  | ofNat m =>
    have hmod : m % 2 = 0 := by
      have : Int.ofNat m = (m : ℤ) := rfl
      rw [this] at hk
      omega
    have hm : m = 2 * (m / 2) := by omega
    dsimp only [SL2Z.zpow]
    rw [hm]
    exact SL2Z_powNat_negOne_even (m / 2)
  | negSucc m =>
    have hmod : (m + 1) % 2 = 0 := by
      have : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [this] at hk
      omega
    have hm : m + 1 = 2 * ((m + 1) / 2) := by omega
    dsimp only [SL2Z.zpow]
    rw [hm, SL2Z_powNat_negOne_even]
    apply SL2Z_ext <;> decide

private lemma part4 (A : SL2Z) :
    ∃ (G : Grp) (toG : torusBundleCarrier → G.Carrier) (ofG : G.Carrier → torusBundleCarrier),
      (∀ x, ofG (toG x) = x) ∧
      (∀ y, toG (ofG y) = y) ∧
      (∀ x y, toG (torusBundleMul A x y) = G.mul (toG x) (toG y)) ∧
      (∀ x, toG (torusBundleInv A x) = G.inv (toG x)) ∧
      (A = catMap →
        (∀ a b c d : G.Carrier, S_mo_318869.comm G (S_mo_318869.comm G a b) (S_mo_318869.comm G c d) = G.one) ∧
        (∀ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n → ¬ IsAbelianSubgrp G H)) ∧
      ((A = SL2Z.one ∨ A = SL2Z.negOne) →
        ∃ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n ∧ IsAbelianSubgrp G H) := by
  refine ⟨torusBundleGrp A, id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro hA
    subst hA
    constructor
    · intro a b c d
      have hcomm_snd : ∀ x y : torusBundleCarrier,
          (S_mo_318869.comm (torusBundleGrp catMap) x y).2 = 0 := by
        intro x y
        dsimp only [S_mo_318869.comm, torusBundleGrp, torusBundleMul, torusBundleInv]
        ring
      have hu := hcomm_snd a b
      have hv := hcomm_snd c d
      let u := S_mo_318869.comm (torusBundleGrp catMap) a b
      let v := S_mo_318869.comm (torusBundleGrp catMap) c d
      change S_mo_318869.comm (torusBundleGrp catMap) u v = ((0, 0), 0)
      have hcomm_zero : ∀ p q : torusBundleCarrier, p.2 = 0 → q.2 = 0 →
          S_mo_318869.comm (torusBundleGrp catMap) p q = ((0, 0), 0) := by
        intro p q hp hq
        rcases p with ⟨⟨p1, p2⟩, ps⟩
        rcases q with ⟨⟨q1, q2⟩, qs⟩
        dsimp only at hp hq
        subst hp; subst hq
        dsimp only [S_mo_318869.comm, torusBundleGrp, torusBundleMul, torusBundleInv]
        have hz0 : SL2Z.zpow catMap (0 + 0) = SL2Z.one := rfl
        have hzn0 : SL2Z.zpow catMap (-0) = SL2Z.one := rfl
        have hzo : SL2Z.zpow catMap 0 = SL2Z.one := rfl
        rw [hz0, hzn0, hzo, SL2Z_act_one, SL2Z_act_one, SL2Z_act_one, SL2Z_act_one, SL2Z_act_one]
        apply Prod.ext
        · apply Prod.ext <;> dsimp only <;> ring
        · ring
      exact hcomm_zero u v hu hv
    · intro d H hfi hab
      rcases exists_pow_mem_of_finiteIndex (torusBundleGrp catMap) H d hfi ((0, 0), 1) with ⟨k, hk, htk⟩
      rcases exists_pow_mem_of_finiteIndex (torusBundleGrp catMap) H d hfi ((1, 0), 0) with ⟨m, hm, hem⟩
      rw [torusBundle_powNat_t] at htk
      rw [torusBundle_powNat_e1] at hem
      have hcomm_eq := hab ((0, 0), (k : ℤ)) (((m : ℤ), 0), 0) htk hem
      have hfst := congrArg (fun x : torusBundleCarrier => x.1.2) hcomm_eq
      dsimp only [torusBundleGrp, torusBundleMul, SL2Z.zpow, SL2Z.act] at hfst
      have hpos := catMap_powNat_pos k hk
      have hcm : (SL2Z.powNat catMap k).c * (m : ℤ) = 0 := by simpa using hfst
      have hc_ge : 1 ≤ (SL2Z.powNat catMap k).c := hpos.2.2.1
      rcases Int.mul_eq_zero.mp hcm with hc0 | hm0 <;> omega
  · rintro (rfl | rfl)
    · let Hall : Subgrp (torusBundleGrp SL2Z.one) :=
        { mem := fun _ => True
          one_mem := trivial
          mul_mem := fun _ _ => trivial
          inv_mem := fun _ => trivial }
      refine ⟨1, Hall, ⟨Nat.zero_lt_one, fun _ => ((0, 0), 0), ?_⟩, ?_⟩
      · intro x; refine ⟨⟨0, Nat.zero_lt_one⟩, trivial, fun j _ => Fin.ext (by omega)⟩
      · intro a b _ _
        dsimp only [torusBundleGrp, torusBundleMul]
        rw [SL2Z_zpow_one, SL2Z_zpow_one, SL2Z_act_one, SL2Z_act_one]
        apply Prod.ext
        · apply Prod.ext <;> dsimp only <;> ring
        · ring
    · let Heven : Subgrp (torusBundleGrp SL2Z.negOne) :=
        { mem := fun x => x.2 % 2 = 0
          one_mem := by decide
          mul_mem := fun ha hb => by
            dsimp only [torusBundleGrp, torusBundleMul]
            omega
          inv_mem := fun ha => by
            dsimp only [torusBundleGrp, torusBundleInv]
            omega }
      let tr : Fin 2 → torusBundleCarrier := fun i =>
        match i.val with
        | 0 => ((0, 0), 0)
        | _ => ((0, 0), 1)
      refine ⟨2, Heven, ⟨by decide, tr, ?_⟩, ?_⟩
      · intro x
        by_cases hx : x.2 % 2 = 0
        · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
          · change (x.2 + -(0 : ℤ)) % 2 = 0
            omega
          · rintro ⟨jv, hjv⟩ hj
            match jv with
            | 0 => rfl
            | 1 =>
              change (x.2 + -(1 : ℤ)) % 2 = 0 at hj
              omega
            | _ + 2 => omega
        · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
          · change (x.2 + -(1 : ℤ)) % 2 = 0
            omega
          · rintro ⟨jv, hjv⟩ hj
            match jv with
            | 0 =>
              change (x.2 + -(0 : ℤ)) % 2 = 0 at hj
              omega
            | 1 => rfl
            | _ + 2 => omega
      · intro a b ha hb
        dsimp only [torusBundleGrp, torusBundleMul]
        rw [SL2Z_zpow_negOne_even a.2 ha, SL2Z_zpow_negOne_even b.2 hb,
          SL2Z_act_one, SL2Z_act_one]
        apply Prod.ext
        · apply Prod.ext <;> dsimp only <;> ring
        · ring

private theorem main_proved : type_of% @OMA.S_mo_318869.main :=
  ⟨@part1, part2, part3, part4⟩

end OMA.P_mo_318869

theorem OMA.solution : type_of% @OMA.S_mo_318869.main :=
  OMA.P_mo_318869.main_proved
