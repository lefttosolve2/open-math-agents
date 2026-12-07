import OMAStatements.S_mo_127956

/-!
# Non-closed projective orbit in the symmetric square representation of U(H)

We construct a strongly continuous, topologically irreducible unitary representation
of `U(H)` on `H = ℓ²(ℕ, ℂ)` realized via the Hilbert–Schmidt symmetric square
`Sym²(H) ⊆ ℓ²(ℕ × ℕ, ℂ)`, and exhibit nonzero vectors `v, w` such that `w` lies
in the norm closure of `U(H) · v` while `c • π U v ≠ w` for every `c ∈ ℂ` and
`U ∈ U(H)`.
-/

namespace OMA.P_mo_127956

open scoped BigOperators Topology
open Filter OMA.S_mo_127956

noncomputable abbrev H := SepHilb
noncomputable abbrev H2 := lp (fun _ : ℕ × ℕ => ℂ) 2

lemma eq_of_norm_sq_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) (h : ‖y‖ ^ 2 = ‖x‖ ^ 2) : ‖y‖ = ‖x‖ := by
  nlinarith [norm_nonneg y, norm_nonneg x]

lemma lp_summable_norm_sq {α : Type*} (x : lp (fun _ : α => ℂ) 2) :
    Summable (fun i : α => ‖x i‖ ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num)
  simpa using h

lemma memℓp_of_summable_norm_sq {α : Type*} {f : α → ℂ}
    (hf : Summable (fun i : α => ‖f i‖ ^ 2)) : Memℓp f 2 := by
  refine memℓp_gen ?_
  simpa using hf

lemma lp_norm_sq_eq_tsum {α : Type*} (x : lp (fun _ : α => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : α, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  simpa using h

lemma lp_ext_iff {α : Type*} {x y : lp (fun _ : α => ℂ) 2} :
    x = y ↔ ∀ i, x i = y i :=
  ⟨fun h _ => h ▸ rfl, fun h => lp.ext (funext h)⟩

lemma tsum_eq_sum_add_tsum_ite {α : Type*} [DecidableEq α] (S : Finset α) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∑' x : α, f x = (∑ x ∈ S, f x) + ∑' x : α, (if x ∈ S then 0 else f x) := by
  have h1 : Summable fun x => if x ∈ S then f x else 0 :=
    summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
  have h2 : Summable fun x => if x ∈ S then 0 else f x :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact le_rfl; exact hf_nn x])
      (fun x => by split_ifs <;> [exact hf_nn x; exact le_rfl]) hf
  have hsp : ∑' x : α, f x =
      ∑' x : α, ((if x ∈ S then f x else 0) + (if x ∈ S then 0 else f x)) :=
    tsum_congr fun x => by by_cases hx : x ∈ S <;> simp [hx]
  have hleft : (∑' x : α, if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
    rw [tsum_eq_sum (s := S) fun x hx => if_neg hx]
    exact Finset.sum_congr rfl fun b hb => if_pos hb
  rw [hsp, h1.tsum_add h2, hleft]

lemma summable_finset_tail_lt {α : Type*} [DecidableEq α] {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset α, ∀ T : Finset α, S ⊆ T →
      (∑' x : α, if x ∈ T then 0 else f x) < δ := by
  have hsum : Tendsto (fun s : Finset α => ∑ x ∈ s, f x) atTop (𝓝 (∑' x : α, f x)) := by
    simpa [HasSum, SummationFilter.unconditional] using hf.hasSum
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum δ hδ)
  refine ⟨S, fun T hT => ?_⟩
  have hdist := hS T hT
  have hle : ∑ x ∈ T, f x ≤ ∑' x : α, f x :=
    Summable.sum_le_tsum T (fun x _ => hf_nn x) hf
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
  have hsp := tsum_eq_sum_add_tsum_ite T hf_nn hf
  linarith

/-! ### Elementary `ℓ²` Tonelli / Fubini helpers for `H2` -/

lemma summable_prod_of_nonneg_iter {g : ℕ × ℕ → ℝ} (hg_nn : ∀ p, 0 ≤ g p)
    (hg_col : ∀ j, Summable (fun i => g (i, j)))
    (hg_row : Summable (fun j => ∑' i, g (i, j))) :
    Summable g ∧ ∑' p : ℕ × ℕ, g p = ∑' j, ∑' i, g (i, j) := by
  have h_le : ∀ s : Finset (ℕ × ℕ), ∑ p ∈ s, g p ≤ ∑' j, ∑' i, g (i, j) := by
    intro s
    let I : Finset ℕ := s.image Prod.fst
    let J : Finset ℕ := s.image Prod.snd
    have h1 : ∑ p ∈ s, g p ≤ ∑ p ∈ I ×ˢ J, g p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hg_nn _)
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have h2 : ∑ p ∈ I ×ˢ J, g p = ∑ j ∈ J, ∑ i ∈ I, g (i, j) := by
      rw [Finset.sum_product_right]
    have h3 : ∑ j ∈ J, ∑ i ∈ I, g (i, j) ≤ ∑ j ∈ J, ∑' i, g (i, j) :=
      Finset.sum_le_sum fun j _ => Summable.sum_le_tsum I (fun _ _ => hg_nn _) (hg_col j)
    have h4 : ∑ j ∈ J, ∑' i, g (i, j) ≤ ∑' j, ∑' i, g (i, j) :=
      Summable.sum_le_tsum J (fun j _ => tsum_nonneg fun i => hg_nn (i, j)) hg_row
    linarith
  have hg_sum : Summable g := summable_of_sum_le hg_nn h_le
  have hg_swap : Summable (fun p : ℕ × ℕ => g p.swap) :=
    hg_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have h_tsum : ∑' p : ℕ × ℕ, g p = ∑' j, ∑' i, g (i, j) := by
    calc ∑' p : ℕ × ℕ, g p
        = ∑' p : ℕ × ℕ, g p.swap := (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) g).symm
      _ = ∑' j, ∑' i, g (i, j) := hg_swap.tsum_prod' (fun j => hg_col j)
  exact ⟨hg_sum, h_tsum⟩

lemma summable_iter_of_prod_nonneg {g : ℕ × ℕ → ℝ} (_hg_nn : ∀ p, 0 ≤ g p) (hg : Summable g) :
    (∀ j, Summable (fun i => g (i, j))) ∧
      Summable (fun j => ∑' i, g (i, j)) ∧
      ∑' p : ℕ × ℕ, g p = ∑' j, ∑' i, g (i, j) := by
  have h_col : ∀ j, Summable (fun i => g (i, j)) := fun j =>
    hg.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hg_swap : Summable (fun p : ℕ × ℕ => g p.swap) :=
    hg.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have h_row : Summable (fun j => ∑' i, g (i, j)) := hg_swap.prod
  have h_eq : ∑' p : ℕ × ℕ, g p = ∑' j, ∑' i, g (i, j) := by
    calc ∑' p : ℕ × ℕ, g p
        = ∑' p : ℕ × ℕ, g p.swap := (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) g).symm
      _ = ∑' j, ∑' i, g (i, j) := hg_swap.tsum_prod' h_col
  exact ⟨h_col, h_row, h_eq⟩

/-! ### Diagonal/off-diagonal bijection `SymPair ≃ ℕ` and `SymSub` -/

abbrev SymPair := { p : ℕ × ℕ // p.1 ≤ p.2 }
abbrev StrictPair := { p : ℕ × ℕ // p.1 < p.2 }

def tri (b : ℕ) : ℕ := b * (b + 1) / 2

lemma tri_succ (b : ℕ) : tri (b + 1) = tri b + (b + 1) := by
  dsimp [tri]
  have h : (b + 1) * (b + 2) = 2 * (b + 1) + b * (b + 1) := by ring
  rw [h, Nat.mul_add_div zero_lt_two]
  omega

lemma tri_lt_of_lt {b₁ b₂ : ℕ} (h : b₁ < b₂) : tri b₁ + b₁ < tri b₂ := by
  induction b₂ with
  | zero => cases h
  | succ k ih =>
    rw [tri_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (by omega)
    · omega

def pairToNat (p : SymPair) : ℕ := tri p.1.2 + p.1.1

lemma pairToNat_injective : Function.Injective pairToNat := by
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
  dsimp [pairToNat] at heq
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := tri_lt_of_lt hlt; omega
    · have := tri_lt_of_lt hgt; omega
  subst hb
  have ha : a₁ = a₂ := by omega
  subst ha
  rfl

lemma pairToNat_surjective : Function.Surjective pairToNat := by
  intro n
  suffices ∀ k : ℕ, ∃ a b : ℕ, a ≤ b ∧ tri b + a = k by
    obtain ⟨a, b, hab, rfl⟩ := this n
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  intro k
  induction k with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a, b, hab, rfl⟩ := ih
    by_cases hlt : a < b
    · exact ⟨a + 1, b, hlt, by omega⟩
    · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
      subst heq
      exact ⟨0, a + 1, Nat.zero_le _, by rw [tri_succ]; omega⟩

noncomputable def symEquivNat : SymPair ≃ ℕ :=
  Equiv.ofBijective pairToNat ⟨pairToNat_injective, pairToNat_surjective⟩

noncomputable def hLpEquivNatFun {α : Type*} (e : α ≃ ℕ) (x : lp (fun _ : α => ℂ) 2) : H :=
  ⟨fun n => x (e.symm n), memℓp_of_summable_norm_sq
    ((e.symm.summable_iff (f := fun a => ‖x a‖ ^ 2)).mpr (lp_summable_norm_sq x))⟩

noncomputable def hLpEquivNatInv {α : Type*} (e : α ≃ ℕ) (y : H) : lp (fun _ : α => ℂ) 2 :=
  ⟨fun a => y (e a), memℓp_of_summable_norm_sq
    ((e.summable_iff (f := fun n => ‖y n‖ ^ 2)).mpr (lp_summable_norm_sq y))⟩

noncomputable def hLpEquivNat (α : Type*) (e : α ≃ ℕ) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] H where
  toFun := hLpEquivNatFun e
  invFun := hLpEquivNatInv e
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  left_inv x := lp.ext (funext fun a => by simp [hLpEquivNatFun, hLpEquivNatInv])
  right_inv y := lp.ext (funext fun n => by simp [hLpEquivNatFun, hLpEquivNatInv])
  norm_map' x := by
    change ‖hLpEquivNatFun e x‖ = ‖x‖
    refine eq_of_norm_sq_eq x (hLpEquivNatFun e x) ?_
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact Equiv.tsum_eq e.symm (fun a => ‖x a‖ ^ 2)

/-! ### Symmetric subspace `SymSub ⊆ H2` and unitary equivalence `SymSub ≃ₗᵢ[ℂ] H` -/

def SymSub : Submodule ℂ H2 where
  carrier := { A : H2 | ∀ i j : ℕ, A (i, j) = A (j, i) }
  zero_mem' _ _ := rfl
  add_mem' hA hB i j := by simp [hA i j, hB i j]
  smul_mem' c _ hA i j := by simp [hA i j]

lemma tsum_symPair {f : SymPair → ℝ} (hf : Summable f) :
    ∑' p : SymPair, f p =
      (∑' i : ℕ, f ⟨(i, i), le_rfl⟩) + ∑' q : StrictPair, f ⟨q.1, q.2.le⟩ := by
  let fdiag : SymPair → ℝ := fun p => if p.1.1 = p.1.2 then f p else 0
  let foff : SymPair → ℝ := fun p => if p.1.1 < p.1.2 then f p else 0
  have hf_eq : f = fdiag + foff := by
    ext ⟨⟨i, j⟩, hij⟩
    dsimp [fdiag, foff]
    rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hlt
    · simp
    · simp [hlt.ne, hlt]
  let incDiag : ℕ → SymPair := fun i => ⟨(i, i), le_rfl⟩
  have hincDiag : Function.Injective incDiag := fun i j h => by
    have := congrArg (fun p : SymPair => p.1.1) h; exact this
  let incOff : StrictPair → SymPair := fun q => ⟨q.1, q.2.le⟩
  have hincOff : Function.Injective incOff := fun ⟨a, _⟩ ⟨b, _⟩ h => by
    have := congrArg Subtype.val h; exact Subtype.ext this
  have hs_diag : Summable fdiag := by
    refine (hincDiag.summable_iff (f := fdiag) ?_).mp ?_
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      have : i ≠ j := fun heq => by
        subst heq; exact hne ⟨i, rfl⟩
      simp [fdiag, this]
    · have : fdiag ∘ incDiag = fun i => f ⟨(i, i), le_rfl⟩ := by ext i; simp [fdiag, incDiag]
      rw [this]
      exact hf.comp_injective hincDiag
  have hs_off : Summable foff := by
    refine (hincOff.summable_iff (f := foff) ?_).mp ?_
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      have hnot : ¬(i < j) := fun hlt => hne ⟨⟨(i, j), hlt⟩, rfl⟩
      simp [foff, hnot]
    · have : foff ∘ incOff = fun q : StrictPair => f ⟨q.1, q.2.le⟩ := by
        ext ⟨⟨i, j⟩, hij⟩; simp [foff, incOff, hij]
      rw [this]
      exact hf.comp_injective hincOff
  have h1 : ∑' p : SymPair, fdiag p = ∑' i : ℕ, f ⟨(i, i), le_rfl⟩ := by
    rw [← hincDiag.tsum_eq]
    · refine tsum_congr fun i => ?_; simp [fdiag, incDiag]
    · rintro ⟨⟨i, j⟩, hij⟩ hp
      by_cases heq : i = j
      · subst heq; exact ⟨i, rfl⟩
      · exfalso; apply hp; simp [fdiag, heq]
  have h2 : ∑' p : SymPair, foff p = ∑' q : StrictPair, f ⟨q.1, q.2.le⟩ := by
    rw [← hincOff.tsum_eq]
    · refine tsum_congr fun ⟨⟨i, j⟩, hij⟩ => ?_; simp [foff, incOff, hij]
    · rintro ⟨⟨i, j⟩, hij⟩ hp
      by_cases hlt : i < j
      · exact ⟨⟨(i, j), hlt⟩, rfl⟩
      · exfalso; apply hp; simp [foff, hlt]
  have hsp : ∑' p : SymPair, f p = ∑' p : SymPair, (fdiag p + foff p) :=
    tsum_congr fun p => congrFun hf_eq p
  rw [hsp, hs_diag.tsum_add hs_off, h1, h2]

lemma summable_prod_of_split {g : ℕ × ℕ → ℝ}
    (hdiag : Summable fun i : ℕ => g (i, i))
    (hup : Summable fun q : StrictPair => g q.1)
    (hlo : Summable fun q : StrictPair => g (q.1.2, q.1.1)) :
    Summable g ∧
      ∑' p : ℕ × ℕ, g p =
        (∑' i : ℕ, g (i, i)) + (∑' q : StrictPair, g q.1) + ∑' q : StrictPair, g (q.1.2, q.1.1) := by
  let gd : ℕ × ℕ → ℝ := fun p => if p.1 = p.2 then g p else 0
  let gu : ℕ × ℕ → ℝ := fun p => if p.1 < p.2 then g p else 0
  let gl : ℕ × ℕ → ℝ := fun p => if p.2 < p.1 then g p else 0
  have hg_eq : g = gd + gu + gl := by
    ext ⟨i, j⟩
    dsimp [gd, gu, gl]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h, h.not_gt]
    · simp
    · simp [h.ne', h, h.not_gt]
  let incD : ℕ → ℕ × ℕ := fun i => (i, i)
  have hincD : Function.Injective incD := fun _ _ h => (Prod.mk.inj h).1
  let incU : StrictPair → ℕ × ℕ := Subtype.val
  have hincU : Function.Injective incU := Subtype.val_injective
  let incL : StrictPair → ℕ × ℕ := fun q => (q.1.2, q.1.1)
  have hincL : Function.Injective incL := fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h => by
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  have hsd : Summable gd := by
    refine (hincD.summable_iff (f := gd) ?_).mp ?_
    · rintro ⟨i, j⟩ hne
      have : i ≠ j := fun heq => by subst heq; exact hne ⟨i, rfl⟩
      simp [gd, this]
    · have : gd ∘ incD = fun i => g (i, i) := by ext i; simp [gd, incD]
      rw [this]; exact hdiag
  have hsu : Summable gu := by
    refine (hincU.summable_iff (f := gu) ?_).mp ?_
    · rintro ⟨i, j⟩ hne
      have hnot : ¬(i < j) := fun hlt => hne ⟨⟨(i, j), hlt⟩, rfl⟩
      simp [gu, hnot]
    · have : gu ∘ incU = fun q : StrictPair => g q.1 := by ext ⟨⟨i, j⟩, hij⟩; simp [gu, incU, hij]
      rw [this]; exact hup
  have hsl : Summable gl := by
    refine (hincL.summable_iff (f := gl) ?_).mp ?_
    · rintro ⟨i, j⟩ hne
      have hnot : ¬(j < i) := fun hlt => hne ⟨⟨(j, i), hlt⟩, rfl⟩
      simp [gl, hnot]
    · have : gl ∘ incL = fun q : StrictPair => g (q.1.2, q.1.1) := by
        ext ⟨⟨i, j⟩, hij⟩; simp [gl, incL, hij]
      rw [this]; exact hlo
  have hsum : Summable g := by rw [hg_eq]; exact (hsd.add hsu).add hsl
  have hd_eq : ∑' p : ℕ × ℕ, gd p = ∑' i : ℕ, g (i, i) := by
    rw [← hincD.tsum_eq]
    · refine tsum_congr fun i => ?_; simp [gd, incD]
    · rintro ⟨i, j⟩ hp
      by_cases heq : i = j
      · subst heq; exact ⟨i, rfl⟩
      · exfalso; apply hp; simp [gd, heq]
  have hu_eq : ∑' p : ℕ × ℕ, gu p = ∑' q : StrictPair, g q.1 := by
    rw [← hincU.tsum_eq]
    · refine tsum_congr fun ⟨⟨i, j⟩, hij⟩ => ?_; simp [gu, incU, hij]
    · rintro ⟨i, j⟩ hp
      by_cases hlt : i < j
      · exact ⟨⟨(i, j), hlt⟩, rfl⟩
      · exfalso; apply hp; simp [gu, hlt]
  have hl_eq : ∑' p : ℕ × ℕ, gl p = ∑' q : StrictPair, g (q.1.2, q.1.1) := by
    rw [← hincL.tsum_eq]
    · refine tsum_congr fun ⟨⟨i, j⟩, hij⟩ => ?_; simp [gl, incL, hij]
    · rintro ⟨i, j⟩ hp
      by_cases hlt : j < i
      · exact ⟨⟨(j, i), hlt⟩, rfl⟩
      · exfalso; apply hp; simp [gl, hlt]
  have htsum : ∑' p : ℕ × ℕ, g p =
      (∑' i : ℕ, g (i, i)) + (∑' q : StrictPair, g q.1) + ∑' q : StrictPair, g (q.1.2, q.1.1) := by
    have hsp : ∑' p : ℕ × ℕ, g p = ∑' p : ℕ × ℕ, ((gd p + gu p) + gl p) :=
      tsum_congr fun p => congrFun hg_eq p
    rw [hsp, (hsd.add hsu).tsum_add hsl, hsd.tsum_add hsu, hd_eq, hu_eq, hl_eq]
  exact ⟨hsum, htsum⟩

lemma summable_split_of_prod {g : ℕ × ℕ → ℝ} (hg : Summable g) :
    Summable (fun i : ℕ => g (i, i)) ∧
      Summable (fun q : StrictPair => g q.1) ∧
      Summable (fun q : StrictPair => g (q.1.2, q.1.1)) ∧
      ∑' p : ℕ × ℕ, g p =
        (∑' i : ℕ, g (i, i)) + (∑' q : StrictPair, g q.1) + ∑' q : StrictPair, g (q.1.2, q.1.1) := by
  have hdiag : Summable (fun i : ℕ => g (i, i)) :=
    hg.comp_injective fun _ _ h => (Prod.mk.inj h).1
  have hup : Summable (fun q : StrictPair => g q.1) :=
    hg.comp_injective Subtype.val_injective
  have hlo : Summable (fun q : StrictPair => g (q.1.2, q.1.1)) :=
    hg.comp_injective fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h => by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  exact ⟨hdiag, hup, hlo, (@summable_prod_of_split g hdiag hup hlo).2⟩

noncomputable def symToH2Fun (c : lp (fun _ : SymPair => ℂ) 2) (p : ℕ × ℕ) : ℂ :=
  if _ : p.1 = p.2 then c ⟨(p.1, p.1), le_rfl⟩
  else if h2 : p.1 < p.2 then ((Real.sqrt 2 : ℂ)⁻¹) * c ⟨p, h2.le⟩
  else ((Real.sqrt 2 : ℂ)⁻¹) * c ⟨(p.2, p.1), (not_lt.mp h2)⟩

lemma symToH2Fun_sym (c : lp (fun _ : SymPair => ℂ) 2) (i j : ℕ) :
    symToH2Fun c (i, j) = symToH2Fun c (j, i) := by
  dsimp [symToH2Fun]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h, h.ne', h.not_gt]
  · simp
  · simp [h.ne', h.not_gt, h.ne, h]

lemma norm_inv_sqrt2_mul_sq (z : ℂ) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) * z‖ ^ 2 = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  ring

lemma norm_sqrt2_mul_sq (z : ℂ) :
    ‖(Real.sqrt 2 : ℂ) * z‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, Real.sq_sqrt (by norm_num)]

lemma symToH2Fun_diag (c : lp (fun _ : SymPair => ℂ) 2) (i : ℕ) :
    symToH2Fun c (i, i) = c ⟨(i, i), le_rfl⟩ := by
  unfold symToH2Fun; exact dif_pos rfl

lemma symToH2Fun_lt (c : lp (fun _ : SymPair => ℂ) 2) {i j : ℕ} (hij : i < j) :
    symToH2Fun c (i, j) = ((Real.sqrt 2 : ℂ)⁻¹) * c ⟨(i, j), hij.le⟩ := by
  unfold symToH2Fun; rw [dif_neg hij.ne, dif_pos hij]

lemma symToH2Fun_gt (c : lp (fun _ : SymPair => ℂ) 2) {i j : ℕ} (hij : i < j) :
    symToH2Fun c (j, i) = ((Real.sqrt 2 : ℂ)⁻¹) * c ⟨(i, j), hij.le⟩ := by
  unfold symToH2Fun; rw [dif_neg hij.ne', dif_neg hij.not_gt]

lemma symToH2Fun_diag_sq (c : lp (fun _ : SymPair => ℂ) 2) (i : ℕ) :
    ‖symToH2Fun c (i, i)‖ ^ 2 = ‖c ⟨(i, i), le_rfl⟩‖ ^ 2 := by
  rw [symToH2Fun_diag]

lemma symToH2Fun_lt_sq (c : lp (fun _ : SymPair => ℂ) 2) {i j : ℕ} (hij : i < j) :
    ‖symToH2Fun c (i, j)‖ ^ 2 = (1 / 2 : ℝ) * ‖c ⟨(i, j), hij.le⟩‖ ^ 2 := by
  rw [symToH2Fun_lt c hij, norm_inv_sqrt2_mul_sq]

lemma symToH2Fun_gt_sq (c : lp (fun _ : SymPair => ℂ) 2) {i j : ℕ} (hij : i < j) :
    ‖symToH2Fun c (j, i)‖ ^ 2 = (1 / 2 : ℝ) * ‖c ⟨(i, j), hij.le⟩‖ ^ 2 := by
  rw [symToH2Fun_gt c hij, norm_inv_sqrt2_mul_sq]

lemma symToH2_mem (c : lp (fun _ : SymPair => ℂ) 2) :
    Memℓp (symToH2Fun c) 2 ∧ ∑' p : ℕ × ℕ, ‖symToH2Fun c p‖ ^ 2 = ‖c‖ ^ 2 := by
  have hc := lp_summable_norm_sq c
  have hdiag : Summable fun i : ℕ => ‖symToH2Fun c (i, i)‖ ^ 2 := by
    have heq : (fun i : ℕ => ‖symToH2Fun c (i, i)‖ ^ 2) = fun i => ‖c ⟨(i, i), le_rfl⟩‖ ^ 2 :=
      funext (symToH2Fun_diag_sq c)
    rw [heq]
    exact hc.comp_injective fun i j h => congrArg (fun p : SymPair => p.1.1) h
  have hup_inj : Function.Injective (fun q : StrictPair => (⟨q.1, q.2.le⟩ : SymPair)) :=
    fun p q h => Subtype.ext (congrArg (fun x : SymPair => x.1) h)
  have hup : Summable fun q : StrictPair => ‖symToH2Fun c q.1‖ ^ 2 := by
    have heq : (fun q : StrictPair => ‖symToH2Fun c q.1‖ ^ 2) =
        fun q => (1 / 2 : ℝ) * ‖c ⟨q.1, q.2.le⟩‖ ^ 2 :=
      funext fun ⟨⟨i, j⟩, hij⟩ => symToH2Fun_lt_sq c hij
    rw [heq]
    exact (hc.comp_injective hup_inj).mul_left _
  have hlo : Summable fun q : StrictPair => ‖symToH2Fun c (q.1.2, q.1.1)‖ ^ 2 := by
    have heq : (fun q : StrictPair => ‖symToH2Fun c (q.1.2, q.1.1)‖ ^ 2) =
        fun q => (1 / 2 : ℝ) * ‖c ⟨q.1, q.2.le⟩‖ ^ 2 :=
      funext fun ⟨⟨i, j⟩, hij⟩ => symToH2Fun_gt_sq c hij
    rw [heq]
    exact (hc.comp_injective hup_inj).mul_left _
  obtain ⟨hg, htsum⟩ := @summable_prod_of_split (fun p : ℕ × ℕ => ‖symToH2Fun c p‖ ^ 2) hdiag hup hlo
  refine ⟨memℓp_of_summable_norm_sq hg, ?_⟩
  rw [htsum, lp_norm_sq_eq_tsum c, tsum_symPair hc]
  have hd_eq : (∑' i : ℕ, ‖symToH2Fun c (i, i)‖ ^ 2) = ∑' i : ℕ, ‖c ⟨(i, i), le_rfl⟩‖ ^ 2 :=
    tsum_congr (symToH2Fun_diag_sq c)
  have hu_eq : (∑' q : StrictPair, ‖symToH2Fun c q.1‖ ^ 2) =
      (1 / 2 : ℝ) * ∑' q : StrictPair, ‖c ⟨q.1, q.2.le⟩‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ⟨⟨i, j⟩, hij⟩ => symToH2Fun_lt_sq c hij
  have hl_eq : (∑' q : StrictPair, ‖symToH2Fun c (q.1.2, q.1.1)‖ ^ 2) =
      (1 / 2 : ℝ) * ∑' q : StrictPair, ‖c ⟨q.1, q.2.le⟩‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ⟨⟨i, j⟩, hij⟩ => symToH2Fun_gt_sq c hij
  rw [hd_eq, hu_eq, hl_eq]
  set D : ℝ := ∑' i : ℕ, ‖c ⟨(i, i), le_rfl⟩‖ ^ 2
  set O : ℝ := ∑' q : StrictPair, ‖c ⟨q.1, q.2.le⟩‖ ^ 2
  ring

noncomputable def h2ToSymFun (A : H2) (p : SymPair) : ℂ :=
  if p.1.1 = p.1.2 then A p.1 else (Real.sqrt 2 : ℂ) * A p.1

lemma h2ToSym_mem (A : H2) : Memℓp (h2ToSymFun A) 2 := by
  obtain ⟨hdiag, hup, _, _⟩ := summable_split_of_prod (lp_summable_norm_sq A)
  let gd : SymPair → ℝ := fun p => if p.1.1 = p.1.2 then ‖h2ToSymFun A p‖ ^ 2 else 0
  let go : SymPair → ℝ := fun p => if p.1.1 < p.1.2 then ‖h2ToSymFun A p‖ ^ 2 else 0
  have hsplit : (fun p : SymPair => ‖h2ToSymFun A p‖ ^ 2) = gd + go := by
    ext ⟨⟨i, j⟩, hij⟩
    dsimp [gd, go]
    rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hlt
    · simp
    · simp [hlt.ne, hlt]
  let incD : ℕ → SymPair := fun i => ⟨(i, i), le_rfl⟩
  have hincD : Function.Injective incD := fun _ _ h => by
    have := congrArg (fun p : SymPair => p.1.1) h; exact this
  let incO : StrictPair → SymPair := fun q => ⟨q.1, q.2.le⟩
  have hincO : Function.Injective incO := fun p q h =>
    Subtype.ext (congrArg (fun x : SymPair => x.1) h)
  have hsd : Summable gd := by
    refine (hincD.summable_iff (f := gd) ?_).mp ?_
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      have : i ≠ j := fun heq => by subst heq; exact hne ⟨i, rfl⟩
      simp [gd, this]
    · have : gd ∘ incD = fun i => ‖A (i, i)‖ ^ 2 := by ext i; simp [gd, incD, h2ToSymFun]
      rw [this]; exact hdiag
  have hso : Summable go := by
    refine (hincO.summable_iff (f := go) ?_).mp ?_
    · rintro ⟨⟨i, j⟩, hij⟩ hne
      have hnot : ¬(i < j) := fun hlt => hne ⟨⟨(i, j), hlt⟩, rfl⟩
      simp [go, hnot]
    · have : go ∘ incO = fun q : StrictPair => 2 * ‖A q.1‖ ^ 2 := by
        ext ⟨⟨i, j⟩, hij⟩
        simp only [Function.comp_apply, go, incO, hij, ↓reduceIte, h2ToSymFun, hij.ne]
        exact norm_sqrt2_mul_sq _
      rw [this]; exact hup.mul_left 2
  refine memℓp_of_summable_norm_sq ?_
  rw [hsplit]
  exact hsd.add hso

noncomputable def symToH2Map (c : lp (fun _ : SymPair => ℂ) 2) : SymSub :=
  ⟨⟨symToH2Fun c, (symToH2_mem c).1⟩, symToH2Fun_sym c⟩

noncomputable def h2ToSymMap (A : SymSub) : lp (fun _ : SymPair => ℂ) 2 :=
  ⟨h2ToSymFun A.1, h2ToSym_mem A.1⟩

noncomputable def symLpEquivSub : lp (fun _ : SymPair => ℂ) 2 ≃ₗᵢ[ℂ] SymSub where
  toFun := symToH2Map
  invFun := h2ToSymMap
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply lp.ext; funext ⟨i, j⟩
    change symToH2Fun (c₁ + c₂) (i, j) = symToH2Fun c₁ (i, j) + symToH2Fun c₂ (i, j)
    dsimp [symToH2Fun]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h, mul_add]
    · simp
    · simp [h.ne', h.not_gt, mul_add]
  map_smul' a c := by
    apply Subtype.ext; apply lp.ext; funext ⟨i, j⟩
    change symToH2Fun (a • c) (i, j) = a * symToH2Fun c (i, j)
    dsimp [symToH2Fun]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h]; ring
    · simp
    · simp [h.ne', h.not_gt]; ring
  left_inv c := by
    apply lp.ext; funext ⟨⟨i, j⟩, hij⟩
    change h2ToSymFun (symToH2Map c).1 ⟨(i, j), hij⟩ = c ⟨(i, j), hij⟩
    dsimp [h2ToSymFun, symToH2Map, symToH2Fun]
    rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hlt
    · simp
    · have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      simp [hlt.ne, hlt]
  right_inv A := by
    apply Subtype.ext; apply lp.ext; funext ⟨i, j⟩
    change symToH2Fun (h2ToSymMap A) (i, j) = A.1 (i, j)
    dsimp [symToH2Fun, h2ToSymMap, h2ToSymFun]
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp
    · have hsym := A.2 i j
      simp [hgt.ne', hgt.not_gt, hgt.ne, hsym]
  norm_map' c := by
    change ‖symToH2Map c‖ = ‖c‖
    refine eq_of_norm_sq_eq c (symToH2Map c) ?_
    change ‖(⟨symToH2Fun c, (symToH2_mem c).1⟩ : H2)‖ ^ 2 = ‖c‖ ^ 2
    rw [lp_norm_sq_eq_tsum]
    exact (symToH2_mem c).2

noncomputable def symSubEquivH : SymSub ≃ₗᵢ[ℂ] H :=
  symLpEquivSub.symm.trans (hLpEquivNat SymPair symEquivNat)

/-! ### Left and right actions `L(U)`, `R(U)` on `H2` -/

noncomputable def col (A : H2) (j : ℕ) : H :=
  ⟨fun i => A (i, j), memℓp_of_summable_norm_sq
    ((lp_summable_norm_sq A).comp_injective fun _ _ h => (Prod.mk.inj h).1)⟩

@[simp] lemma col_apply (A : H2) (i j : ℕ) : col A j i = A (i, j) := rfl

lemma col_add (A B : H2) (j : ℕ) : col (A + B) j = col A j + col B j :=
  lp.ext (funext fun _ => rfl)

lemma col_smul (c : ℂ) (A : H2) (j : ℕ) : col (c • A) j = c • col A j :=
  lp.ext (funext fun _ => rfl)

noncomputable def swapH2Fun (A : H2) : H2 :=
  ⟨fun p => A p.swap, memℓp_of_summable_norm_sq
    ((lp_summable_norm_sq A).comp_injective (Equiv.prodComm ℕ ℕ).injective)⟩

noncomputable def swapH2 : H2 ≃ₗᵢ[ℂ] H2 where
  toFun := swapH2Fun
  invFun := swapH2Fun
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  left_inv _ := lp.ext (funext fun ⟨_, _⟩ => rfl)
  right_inv _ := lp.ext (funext fun ⟨_, _⟩ => rfl)
  norm_map' A := by
    change ‖swapH2Fun A‖ = ‖A‖
    refine eq_of_norm_sq_eq A (swapH2Fun A) ?_
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p => ‖A p‖ ^ 2)

@[simp] lemma swapH2_apply (A : H2) (i j : ℕ) : swapH2 A (i, j) = A (j, i) := rfl

lemma swapH2_swapH2 (A : H2) : swapH2 (swapH2 A) = A :=
  lp.ext (funext fun ⟨_, _⟩ => rfl)

lemma leftAct_mem (U : H ≃ₗᵢ[ℂ] H) (A : H2) :
    Memℓp (fun p : ℕ × ℕ => (U (col A p.2)) p.1) 2 ∧
      ∑' p : ℕ × ℕ, ‖(U (col A p.2)) p.1‖ ^ 2 = ‖A‖ ^ 2 := by
  have ⟨_, h_row, h_eq⟩ := summable_iter_of_prod_nonneg (fun p => sq_nonneg ‖A p‖)
    (lp_summable_norm_sq A)
  have h_col_U : ∀ j, Summable fun i => ‖(U (col A j)) i‖ ^ 2 := fun j =>
    lp_summable_norm_sq (U (col A j))
  have h_tsum_j : ∀ j, ∑' i, ‖(U (col A j)) i‖ ^ 2 = ∑' i, ‖A (i, j)‖ ^ 2 := fun j => by
    have hu : ‖U (col A j)‖ ^ 2 = ‖col A j‖ ^ 2 := by rw [U.norm_map]
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum] at hu
    simpa using hu
  have h_row_U : Summable fun j => ∑' i, ‖(U (col A j)) i‖ ^ 2 := by
    simpa [h_tsum_j] using h_row
  obtain ⟨hg, htsum⟩ := summable_prod_of_nonneg_iter (fun p => sq_nonneg ‖(U (col A p.2)) p.1‖)
    h_col_U h_row_U
  refine ⟨memℓp_of_summable_norm_sq hg, ?_⟩
  rw [htsum]
  have h_eq1 : (∑' j, ∑' i, ‖(U (col A j)) i‖ ^ 2) = ∑' j, ∑' i, ‖A (i, j)‖ ^ 2 :=
    tsum_congr h_tsum_j
  rw [h_eq1, ← h_eq, lp_norm_sq_eq_tsum]

noncomputable def leftActFun (U : H ≃ₗᵢ[ℂ] H) (A : H2) : H2 :=
  ⟨fun p => (U (col A p.2)) p.1, (leftAct_mem U A).1⟩

noncomputable def leftAct (U : H ≃ₗᵢ[ℂ] H) : H2 ≃ₗᵢ[ℂ] H2 where
  toFun := leftActFun U
  invFun := leftActFun U.symm
  map_add' A B := by
    apply lp.ext; funext ⟨i, j⟩
    change (U (col (A + B) j)) i = (U (col A j)) i + (U (col B j)) i
    rw [col_add, map_add]
    rfl
  map_smul' c A := by
    apply lp.ext; funext ⟨i, j⟩
    change (U (col (c • A) j)) i = c * (U (col A j)) i
    rw [col_smul, map_smul]
    rfl
  left_inv A := by
    apply lp.ext; funext ⟨i, j⟩
    have hcol : col (leftActFun U A) j = U (col A j) := lp.ext (funext fun _ => rfl)
    change (U.symm (col (leftActFun U A) j)) i = A (i, j)
    rw [hcol, U.symm_apply_apply]
    rfl
  right_inv A := by
    apply lp.ext; funext ⟨i, j⟩
    have hcol : col (leftActFun U.symm A) j = U.symm (col A j) := lp.ext (funext fun _ => rfl)
    change (U (col (leftActFun U.symm A) j)) i = A (i, j)
    rw [hcol, U.apply_symm_apply]
    rfl
  norm_map' A := by
    change ‖leftActFun U A‖ = ‖A‖
    refine eq_of_norm_sq_eq A (leftActFun U A) ?_
    rw [lp_norm_sq_eq_tsum]
    exact (leftAct_mem U A).2

@[simp] lemma leftAct_apply (U : H ≃ₗᵢ[ℂ] H) (A : H2) (i j : ℕ) :
    leftAct U A (i, j) = (U (col A j)) i := rfl

lemma col_leftAct (U : H ≃ₗᵢ[ℂ] H) (A : H2) (j : ℕ) :
    col (leftAct U A) j = U (col A j) := lp.ext (funext fun _ => rfl)

lemma leftAct_refl : leftAct (LinearIsometryEquiv.refl ℂ H) = LinearIsometryEquiv.refl ℂ H2 := by
  ext A ⟨i, j⟩; rfl

lemma leftAct_trans (U₁ U₂ : H ≃ₗᵢ[ℂ] H) :
    leftAct (U₁.trans U₂) = (leftAct U₁).trans (leftAct U₂) := by
  apply LinearIsometryEquiv.ext; intro A
  apply lp.ext; funext ⟨i, j⟩
  change ((U₁.trans U₂) (col A j)) i = (U₂ (col (leftAct U₁ A) j)) i
  rw [col_leftAct]
  rfl

noncomputable def rightAct (U : H ≃ₗᵢ[ℂ] H) : H2 ≃ₗᵢ[ℂ] H2 :=
  swapH2.trans ((leftAct U).trans swapH2)

@[simp] lemma rightAct_apply (U : H ≃ₗᵢ[ℂ] H) (A : H2) (i j : ℕ) :
    rightAct U A (i, j) = (U (col (swapH2 A) i)) j := rfl

lemma rightAct_refl : rightAct (LinearIsometryEquiv.refl ℂ H) = LinearIsometryEquiv.refl ℂ H2 := by
  apply LinearIsometryEquiv.ext; intro A
  apply lp.ext; funext ⟨i, j⟩
  simp [rightAct]

lemma rightAct_trans (U₁ U₂ : H ≃ₗᵢ[ℂ] H) :
    rightAct (U₁.trans U₂) = (rightAct U₁).trans (rightAct U₂) := by
  apply LinearIsometryEquiv.ext; intro A
  dsimp [rightAct]
  rw [leftAct_trans]
  apply lp.ext; funext ⟨i, j⟩
  change swapH2 (leftAct U₂ (leftAct U₁ (swapH2 A))) (i, j) =
    swapH2 (leftAct U₂ (swapH2 (swapH2 (leftAct U₁ (swapH2 A))))) (i, j)
  rw [swapH2_swapH2]

/-! ### Basis vectors `e_i` and `E_{i,j}`, commutation `L(U) ∘ R(V) = R(V) ∘ L(U)` -/

noncomputable def basisH (i : ℕ) : H :=
  ⟨fun k => if k = i then 1 else 0, memℓp_of_summable_norm_sq
    (summable_of_ne_finset_zero (s := {i}) fun k hk => by
      simp [Finset.mem_singleton.not.mp hk])⟩

@[simp] lemma basisH_apply (i k : ℕ) : basisH i k = if k = i then 1 else 0 := rfl

lemma basisH_norm (i : ℕ) : ‖basisH i‖ = 1 := by
  have h : ‖basisH i‖ ^ 2 = 1 := by
    rw [lp_norm_sq_eq_tsum]
    have hsum : ∑' k : ℕ, ‖basisH i k‖ ^ 2 = ∑ k ∈ ({i} : Finset ℕ), ‖basisH i k‖ ^ 2 :=
      tsum_eq_sum fun k hk => by simp [Finset.mem_singleton.not.mp hk]
    rw [hsum]
    simp
  nlinarith [norm_nonneg (basisH i)]

noncomputable def basisH2 (i j : ℕ) : H2 :=
  ⟨fun p => if p = (i, j) then 1 else 0, memℓp_of_summable_norm_sq
    (summable_of_ne_finset_zero (s := {(i, j)}) fun p hp => by
      simp [Finset.mem_singleton.not.mp hp])⟩

@[simp] lemma basisH2_apply (i j k l : ℕ) :
    basisH2 i j (k, l) = if (k, l) = (i, j) then 1 else 0 := rfl

lemma basisH2_apply' (p q : ℕ × ℕ) :
    basisH2 p.1 p.2 q = if q = p then 1 else 0 := by
  rcases q with ⟨a, b⟩; rfl

lemma swapH2_basisH2 (i j : ℕ) : swapH2 (basisH2 i j) = basisH2 j i := by
  apply lp.ext; funext ⟨k, l⟩
  simp only [swapH2_apply, basisH2_apply, Prod.mk.injEq]
  by_cases hk : k = j <;> by_cases hl : l = i <;> simp [hk, hl]

lemma col_basisH2 (i j l : ℕ) :
    col (basisH2 i j) l = if l = j then basisH i else 0 := by
  apply lp.ext; funext k
  by_cases hl : l = j <;> by_cases hk : k = i <;> simp [hl, hk]

lemma leftAct_basisH2 (U : H ≃ₗᵢ[ℂ] H) (i j k l : ℕ) :
    leftAct U (basisH2 i j) (k, l) = if l = j then (U (basisH i)) k else 0 := by
  rw [leftAct_apply, col_basisH2]
  split_ifs <;> simp

lemma rightAct_basisH2 (V : H ≃ₗᵢ[ℂ] H) (i j k l : ℕ) :
    rightAct V (basisH2 i j) (k, l) = if k = i then (V (basisH j)) l else 0 := by
  rw [rightAct_apply, swapH2_basisH2, col_basisH2]
  split_ifs <;> simp

lemma leftAct_rightAct_basisH2 (U V : H ≃ₗᵢ[ℂ] H) (i j : ℕ) :
    leftAct U (rightAct V (basisH2 i j)) = rightAct V (leftAct U (basisH2 i j)) := by
  apply lp.ext; funext ⟨k, l⟩
  have h1 : col (rightAct V (basisH2 i j)) l = (V (basisH j)) l • basisH i := by
    apply lp.ext; funext m
    rw [col_apply, rightAct_basisH2]
    by_cases hm : m = i <;> simp [hm]
  have h2 : col (swapH2 (leftAct U (basisH2 i j))) k = (U (basisH i)) k • basisH j := by
    apply lp.ext; funext m
    rw [col_apply, swapH2_apply, leftAct_basisH2]
    by_cases hm : m = j <;> simp [hm]
  change (U (col (rightAct V (basisH2 i j)) l)) k =
    (V (col (swapH2 (leftAct U (basisH2 i j))) k)) l
  rw [h1, map_smul, h2, map_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma h2_approx (A : H2) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℕ × ℕ), ‖A - ∑ p ∈ S, A p • basisH2 p.1 p.2‖ < ε := by
  obtain ⟨S, hS⟩ := summable_finset_tail_lt (fun p => sq_nonneg ‖A p‖)
    (lp_summable_norm_sq A) (sq_pos_of_pos hε)
  refine ⟨S, ?_⟩
  have hdiff_apply : ∀ q : ℕ × ℕ,
      (A - ∑ p ∈ S, A p • basisH2 p.1 p.2) q = if q ∈ S then 0 else A q := by
    intro q
    simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, basisH2_apply']
    by_cases hq : q ∈ S
    · rw [Finset.sum_eq_single q (fun p _ hpq => by rw [if_neg hpq.symm, mul_zero])
        (fun h => absurd hq h), if_pos rfl, mul_one, sub_self, if_pos hq]
    · rw [Finset.sum_eq_zero fun p hp => by
          have hpq : q ≠ p := fun h => hq (h ▸ hp)
          rw [if_neg hpq, mul_zero], sub_zero, if_neg hq]
  have hnorm_sq : ‖A - ∑ p ∈ S, A p • basisH2 p.1 p.2‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    have h_tsum_diff : ∑' q : ℕ × ℕ, ‖(A - ∑ p ∈ S, A p • basisH2 p.1 p.2) q‖ ^ 2 =
        ∑' q : ℕ × ℕ, (if q ∈ S then 0 else ‖A q‖ ^ 2) := by
      refine tsum_congr fun q => ?_
      rw [hdiff_apply]
      split_ifs <;> simp
    rw [h_tsum_diff]
    exact hS S le_rfl
  nlinarith [norm_nonneg (A - ∑ p ∈ S, A p • basisH2 p.1 p.2)]

lemma dense_span_basisH2 :
    Dense ((Submodule.span ℂ (Set.range fun p : ℕ × ℕ => basisH2 p.1 p.2) : Submodule ℂ H2) : Set H2) := by
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨S, hS⟩ := h2_approx A hε
  refine ⟨∑ p ∈ S, A p • basisH2 p.1 p.2, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hS
  · exact Submodule.sum_mem _ fun p _ =>
      (Submodule.span ℂ (Set.range fun p : ℕ × ℕ => basisH2 p.1 p.2)).smul_mem (A p)
        (Submodule.subset_span (Set.mem_range.mpr ⟨p, rfl⟩))

lemma leftAct_rightAct_comm (U V : H ≃ₗᵢ[ℂ] H) (A : H2) :
    leftAct U (rightAct V A) = rightAct V (leftAct U A) := by
  have hc1 : Continuous (fun X => leftAct U (rightAct V X)) :=
    (leftAct U).continuous.comp (rightAct V).continuous
  have hc2 : Continuous (fun X => rightAct V (leftAct U X)) :=
    (rightAct V).continuous.comp (leftAct U).continuous
  have hclosed : IsClosed { X : H2 | leftAct U (rightAct V X) = rightAct V (leftAct U X) } :=
    isClosed_eq hc1 hc2
  have h_sub : ((Submodule.span ℂ (Set.range fun p : ℕ × ℕ => basisH2 p.1 p.2) :
      Submodule ℂ H2) : Set H2) ⊆
      { X : H2 | leftAct U (rightAct V X) = rightAct V (leftAct U X) } := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact leftAct_rightAct_basisH2 U V p.1 p.2
    | zero => simp
    | add x y _ _ hx hy => dsimp at hx hy ⊢; rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul c x _ hx => dsimp at hx ⊢; rw [map_smul, map_smul, map_smul, map_smul, hx]
  have h_univ : Set.univ ⊆ { X : H2 | leftAct U (rightAct V X) = rightAct V (leftAct U X) } := by
    rw [← dense_span_basisH2.closure_eq]
    exact closure_minimal h_sub hclosed
  exact h_univ (Set.mem_univ A)

/-! ### Representation `Φ(U)` on `H2`, restriction `repSym(U)` to `SymSub`, and `piRep(U)` on `H` -/

noncomputable def repH2 (U : H ≃ₗᵢ[ℂ] H) : H2 ≃ₗᵢ[ℂ] H2 :=
  (leftAct U).trans (rightAct U)

lemma repH2_refl : repH2 (LinearIsometryEquiv.refl ℂ H) = LinearIsometryEquiv.refl ℂ H2 := by
  dsimp [repH2]
  rw [leftAct_refl, rightAct_refl]
  rfl

lemma repH2_trans (U₁ U₂ : H ≃ₗᵢ[ℂ] H) :
    repH2 (U₁.trans U₂) = (repH2 U₁).trans (repH2 U₂) := by
  apply LinearIsometryEquiv.ext; intro A
  dsimp [repH2]
  rw [leftAct_trans, rightAct_trans]
  change rightAct U₂ (rightAct U₁ (leftAct U₂ (leftAct U₁ A))) =
    rightAct U₂ (leftAct U₂ (rightAct U₁ (leftAct U₁ A)))
  rw [← leftAct_rightAct_comm U₂ U₁ (leftAct U₁ A)]

lemma repH2_mem_sym (U : H ≃ₗᵢ[ℂ] H) {A : H2} (hA : A ∈ SymSub) :
    repH2 U A ∈ SymSub := by
  have hswapA : swapH2 A = A := by
    apply lp.ext; funext ⟨i, j⟩; exact hA j i
  have h_eq : swapH2 (repH2 U A) = repH2 U A := by
    change swapH2 (rightAct U (leftAct U A)) = rightAct U (leftAct U A)
    calc swapH2 (rightAct U (leftAct U A))
        = swapH2 (swapH2 (leftAct U (swapH2 (leftAct U A)))) := rfl
      _ = leftAct U (swapH2 (leftAct U A)) := swapH2_swapH2 _
      _ = leftAct U (swapH2 (leftAct U (swapH2 A))) := by rw [hswapA]
      _ = leftAct U (rightAct U A) := rfl
      _ = rightAct U (leftAct U A) := leftAct_rightAct_comm U U A
  intro i j
  exact (lp_ext_iff.mp h_eq (i, j)).symm

noncomputable def repSym (U : H ≃ₗᵢ[ℂ] H) : SymSub ≃ₗᵢ[ℂ] SymSub where
  toFun A := ⟨repH2 U A.1, repH2_mem_sym U A.2⟩
  invFun A := ⟨repH2 U.symm A.1, repH2_mem_sym U.symm A.2⟩
  map_add' A B := Subtype.ext ((repH2 U).map_add A.1 B.1)
  map_smul' c A := Subtype.ext ((repH2 U).map_smul c A.1)
  left_inv A := Subtype.ext (by
    have h1 : U.trans U.symm = LinearIsometryEquiv.refl ℂ H := by ext x; simp
    change repH2 U.symm (repH2 U A.1) = A.1
    rw [show repH2 U.symm (repH2 U A.1) = ((repH2 U).trans (repH2 U.symm)) A.1 from rfl,
      ← repH2_trans, h1, repH2_refl]
    rfl)
  right_inv A := Subtype.ext (by
    have h1 : U.symm.trans U = LinearIsometryEquiv.refl ℂ H := by ext x; simp
    change repH2 U (repH2 U.symm A.1) = A.1
    rw [show repH2 U (repH2 U.symm A.1) = ((repH2 U.symm).trans (repH2 U)) A.1 from rfl,
      ← repH2_trans, h1, repH2_refl]
    rfl)
  norm_map' A := (repH2 U).norm_map A.1

noncomputable def piRep (U : H ≃ₗᵢ[ℂ] H) : H ≃ₗᵢ[ℂ] H :=
  symSubEquivH.symm.trans ((repSym U).trans symSubEquivH)

lemma piRep_apply (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    piRep U x = symSubEquivH ⟨repH2 U (symSubEquivH.symm x).1,
      repH2_mem_sym U (symSubEquivH.symm x).2⟩ := rfl

lemma piRep_refl : piRep (LinearIsometryEquiv.refl ℂ H) = LinearIsometryEquiv.refl ℂ H := by
  apply LinearIsometryEquiv.ext; intro x
  simp [piRep_apply, repH2_refl]

lemma piRep_trans (U₁ U₂ : H ≃ₗᵢ[ℂ] H) :
    piRep (U₁.trans U₂) = (piRep U₁).trans (piRep U₂) := by
  apply LinearIsometryEquiv.ext; intro x
  simp [piRep_apply, repH2_trans]

/-! ### Strong continuity of `piRep` -/

lemma leftAct_strongly_continuous (U₀ : H ≃ₗᵢ[ℂ] H) (A : H2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ U : H ≃ₗᵢ[ℂ] H, (∀ x ∈ F, ‖U x - U₀ x‖ < δ) → ‖leftAct U A - leftAct U₀ A‖ < ε := by
  classical
  have ⟨_, h_row, _⟩ := summable_iter_of_prod_nonneg (fun p => sq_nonneg ‖A p‖)
    (lp_summable_norm_sq A)
  have h_col_norm : Summable fun j : ℕ => ‖col A j‖ ^ 2 := by
    have heq : (fun j : ℕ => ‖col A j‖ ^ 2) = fun j : ℕ => ∑' i, ‖A (i, j)‖ ^ 2 := by
      ext j; rw [lp_norm_sq_eq_tsum]; rfl
    rw [heq]; exact h_row
  obtain ⟨J, hJ⟩ := summable_finset_tail_lt (fun j => sq_nonneg ‖col A j‖) h_col_norm
    (show (0 : ℝ) < ε ^ 2 / 8 by positivity)
  let F : Finset H := J.image (col A)
  let δ : ℝ := ε / (2 * Real.sqrt ((J.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨F, δ, hδ, fun U hUF => ?_⟩
  have hnorm_sq : ‖leftAct U A - leftAct U₀ A‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    have ⟨_, _, h_iter⟩ := summable_iter_of_prod_nonneg
      (fun p => sq_nonneg ‖(leftAct U A - leftAct U₀ A) p‖)
      (lp_summable_norm_sq (leftAct U A - leftAct U₀ A))
    rw [h_iter]
    have h_col_eq : ∀ j : ℕ,
        ∑' i, ‖(leftAct U A - leftAct U₀ A) (i, j)‖ ^ 2 = ‖U (col A j) - U₀ (col A j)‖ ^ 2 := by
      intro j
      rw [lp_norm_sq_eq_tsum]
      refine tsum_congr fun i => ?_
      simp
    simp_rw [h_col_eq]
    have h_summ_diff : Summable fun j => ‖U (col A j) - U₀ (col A j)‖ ^ 2 := by
      have : (fun j => ‖U (col A j) - U₀ (col A j)‖ ^ 2) =
          fun j => ∑' i, ‖(leftAct U A - leftAct U₀ A) (i, j)‖ ^ 2 :=
        funext fun j => (h_col_eq j).symm
      rw [this]
      exact (summable_iter_of_prod_nonneg
        (fun p => sq_nonneg ‖(leftAct U A - leftAct U₀ A) p‖)
        (lp_summable_norm_sq _)).2.1
    rw [tsum_eq_sum_add_tsum_ite J (fun j => sq_nonneg ‖U (col A j) - U₀ (col A j)‖) h_summ_diff]
    have h_head : ∑ j ∈ J, ‖U (col A j) - U₀ (col A j)‖ ^ 2 < ε ^ 2 / 2 := by
      have h_each : ∀ j ∈ J, ‖U (col A j) - U₀ (col A j)‖ ^ 2 < ε ^ 2 / (4 * ((J.card : ℝ) + 1)) := by
        intro j hj
        have hlt := hUF (col A j) (Finset.mem_image_of_mem _ hj)
        have hlt2 : ‖U (col A j) - U₀ (col A j)‖ ^ 2 < δ ^ 2 := by
          nlinarith [norm_nonneg (U (col A j) - U₀ (col A j))]
        have hδ2 : δ ^ 2 = ε ^ 2 / (4 * ((J.card : ℝ) + 1)) := by
          dsimp [δ]
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        linarith
      by_cases hJe : J = ∅
      · subst hJe; simp; positivity
      · have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
        calc ∑ j ∈ J, ‖U (col A j) - U₀ (col A j)‖ ^ 2
            < ∑ _j ∈ J, ε ^ 2 / (4 * ((J.card : ℝ) + 1)) :=
              Finset.sum_lt_sum_of_nonempty hne h_each
          _ = (J.card : ℝ) * (ε ^ 2 / (4 * ((J.card : ℝ) + 1))) := by simp
          _ < ε ^ 2 / 2 := by
            have hc : (J.card : ℝ) < (J.card : ℝ) + 1 := by linarith
            have hp : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
            have h1 : (J.card : ℝ) / ((J.card : ℝ) + 1) < 1 := (div_lt_one hp).mpr hc
            calc (J.card : ℝ) * (ε ^ 2 / (4 * ((J.card : ℝ) + 1)))
                = ((J.card : ℝ) / ((J.card : ℝ) + 1)) * (ε ^ 2 / 4) := by field_simp
              _ < 1 * (ε ^ 2 / 4) := mul_lt_mul_of_pos_right h1 (by positivity)
              _ < ε ^ 2 / 2 := by linarith [sq_pos_of_pos hε]
    have h_tail_pt : ∀ j : ℕ,
        (if j ∈ J then 0 else ‖U (col A j) - U₀ (col A j)‖ ^ 2) ≤
          4 * (if j ∈ J then 0 else ‖col A j‖ ^ 2) := by
      intro j
      split_ifs
      · simp
      · have hle : ‖U (col A j) - U₀ (col A j)‖ ≤ 2 * ‖col A j‖ := by
          have := norm_sub_le (U (col A j)) (U₀ (col A j))
          rw [U.norm_map, U₀.norm_map] at this
          linarith
        nlinarith [norm_nonneg (U (col A j) - U₀ (col A j)), norm_nonneg (col A j)]
    have h_tail_sum : (∑' j, if j ∈ J then 0 else ‖U (col A j) - U₀ (col A j)‖ ^ 2) ≤
        4 * ∑' j, (if j ∈ J then 0 else ‖col A j‖ ^ 2) := by
      have hs1 : Summable fun j => if j ∈ J then 0 else ‖U (col A j) - U₀ (col A j)‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
          (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) h_summ_diff
      have hs2 : Summable fun j => if j ∈ J then 0 else ‖col A j‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
          (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) h_col_norm
      calc (∑' j, if j ∈ J then 0 else ‖U (col A j) - U₀ (col A j)‖ ^ 2)
          ≤ ∑' j, 4 * (if j ∈ J then 0 else ‖col A j‖ ^ 2) :=
            Summable.tsum_le_tsum h_tail_pt hs1 (hs2.mul_left 4)
        _ = 4 * ∑' j, (if j ∈ J then 0 else ‖col A j‖ ^ 2) := tsum_mul_left
    have h_tail_col : (∑' j, if j ∈ J then 0 else ‖col A j‖ ^ 2) < ε ^ 2 / 8 := hJ J le_rfl
    linarith
  nlinarith [norm_nonneg (leftAct U A - leftAct U₀ A)]

lemma repH2_strongly_continuous (U₀ : H ≃ₗᵢ[ℂ] H) (A : H2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ U : H ≃ₗᵢ[ℂ] H, (∀ x ∈ F, ‖U x - U₀ x‖ < δ) → ‖repH2 U A - repH2 U₀ A‖ < ε := by
  classical
  obtain ⟨F₁, δ₁, hδ₁, hL₁⟩ := leftAct_strongly_continuous U₀ A (half_pos hε)
  obtain ⟨F₂, δ₂, hδ₂, hL₂⟩ :=
    leftAct_strongly_continuous U₀ (swapH2 (leftAct U₀ A)) (half_pos hε)
  refine ⟨F₁ ∪ F₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun U hU => ?_⟩
  have h1 : ‖leftAct U A - leftAct U₀ A‖ < ε / 2 :=
    hL₁ U fun x hx => (hU x (Finset.mem_union_left _ hx)).trans_le (min_le_left _ _)
  have h2 : ‖leftAct U (swapH2 (leftAct U₀ A)) - leftAct U₀ (swapH2 (leftAct U₀ A))‖ < ε / 2 :=
    hL₂ U fun x hx => (hU x (Finset.mem_union_right _ hx)).trans_le (min_le_right _ _)
  have hterm1 : ‖rightAct U (leftAct U A) - rightAct U (leftAct U₀ A)‖ =
      ‖leftAct U A - leftAct U₀ A‖ := by
    rw [← (rightAct U).map_sub, (rightAct U).norm_map]
  have hterm2 : ‖rightAct U (leftAct U₀ A) - rightAct U₀ (leftAct U₀ A)‖ =
      ‖leftAct U (swapH2 (leftAct U₀ A)) - leftAct U₀ (swapH2 (leftAct U₀ A))‖ := by
    change ‖swapH2 (leftAct U (swapH2 (leftAct U₀ A))) -
      swapH2 (leftAct U₀ (swapH2 (leftAct U₀ A)))‖ = _
    rw [← swapH2.map_sub, swapH2.norm_map]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (rightAct U (leftAct U A)) (rightAct U (leftAct U₀ A)) (rightAct U₀ (leftAct U₀ A))
  change ‖rightAct U (leftAct U A) - rightAct U₀ (leftAct U₀ A)‖ < ε
  linarith

lemma piRep_strongly_continuous (U₀ : H ≃ₗᵢ[ℂ] H) (v : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ U : H ≃ₗᵢ[ℂ] H, (∀ x ∈ F, ‖U x - U₀ x‖ < δ) → ‖piRep U v - piRep U₀ v‖ < ε := by
  obtain ⟨F, δ, hδ, hrep⟩ := repH2_strongly_continuous U₀ (symSubEquivH.symm v).1 hε
  refine ⟨F, δ, hδ, fun U hU => ?_⟩
  have hnorm : ‖piRep U v - piRep U₀ v‖ =
      ‖repH2 U (symSubEquivH.symm v).1 - repH2 U₀ (symSubEquivH.symm v).1‖ := by
    rw [piRep_apply, piRep_apply, ← symSubEquivH.map_sub, symSubEquivH.norm_map]
    rfl
  rw [hnorm]
  exact hrep U hU

/-! ### Explicit unitary operators on `H` and action on `basisH2` -/

lemma repH2_basisH2 (U : H ≃ₗᵢ[ℂ] H) (i j p q : ℕ) :
    repH2 U (basisH2 i j) (p, q) = (U (basisH i)) p * (U (basisH j)) q := by
  have hcol : col (swapH2 (leftAct U (basisH2 i j))) p = (U (basisH i)) p • basisH j := by
    apply lp.ext; funext m
    rw [col_apply, swapH2_apply, leftAct_basisH2]
    by_cases hm : m = j <;> simp [hm]
  change rightAct U (leftAct U (basisH2 i j)) (p, q) = _
  rw [rightAct_apply, hcol, map_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

noncomputable def diagPhaseFun (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (x : H) : H :=
  ⟨fun k => z k * x k, memℓp_of_summable_norm_sq (by
    have heq : (fun k => ‖z k * x k‖ ^ 2) = fun k => ‖x k‖ ^ 2 := by
      ext k; rw [norm_mul, hz k, one_mul]
    rw [heq]; exact lp_summable_norm_sq x)⟩

noncomputable def diagPhaseInvFun (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (x : H) : H :=
  ⟨fun k => starRingEnd ℂ (z k) * x k, memℓp_of_summable_norm_sq (by
    have heq : (fun k => ‖starRingEnd ℂ (z k) * x k‖ ^ 2) = fun k => ‖x k‖ ^ 2 := by
      ext k; rw [norm_mul, Complex.norm_conj, hz k, one_mul]
    rw [heq]; exact lp_summable_norm_sq x)⟩

noncomputable def diagPhase (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun := diagPhaseFun z hz
  invFun := diagPhaseInvFun z hz
  map_add' x y := by
    apply lp.ext; funext k
    change z k * (x k + y k) = z k * x k + z k * y k
    ring
  map_smul' c x := by
    apply lp.ext; funext k
    change z k * (c * x k) = c * (z k * x k)
    ring
  left_inv x := by
    apply lp.ext; funext k
    change starRingEnd ℂ (z k) * (z k * x k) = x k
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (z k)) (z k), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz k]
    norm_num
  right_inv x := by
    apply lp.ext; funext k
    change z k * (starRingEnd ℂ (z k) * x k) = x k
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]
    norm_num
  norm_map' x := by
    change ‖diagPhaseFun z hz x‖ = ‖x‖
    refine eq_of_norm_sq_eq x (diagPhaseFun z hz x) ?_
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine tsum_congr fun k => ?_
    change ‖z k * x k‖ ^ 2 = ‖x k‖ ^ 2
    rw [norm_mul, hz k, one_mul]

@[simp] lemma diagPhase_apply (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (x : H) (k : ℕ) :
    diagPhase z hz x k = z k * x k := rfl

lemma repH2_diagPhase (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (A : H2) (i j : ℕ) :
    repH2 (diagPhase z hz) A (i, j) = z i * z j * A (i, j) := by
  change rightAct (diagPhase z hz) (leftAct (diagPhase z hz) A) (i, j) = _
  rw [rightAct_apply, diagPhase_apply, col_apply, swapH2_apply, leftAct_apply, diagPhase_apply, col_apply]
  ring

noncomputable def permHFun (σ : ℕ ≃ ℕ) (x : H) : H :=
  ⟨fun k => x (σ.symm k), memℓp_of_summable_norm_sq
    ((σ.symm.summable_iff (f := fun k => ‖x k‖ ^ 2)).mpr (lp_summable_norm_sq x))⟩

noncomputable def permHInvFun (σ : ℕ ≃ ℕ) (x : H) : H :=
  ⟨fun k => x (σ k), memℓp_of_summable_norm_sq
    ((σ.summable_iff (f := fun k => ‖x k‖ ^ 2)).mpr (lp_summable_norm_sq x))⟩

noncomputable def permH (σ : ℕ ≃ ℕ) : H ≃ₗᵢ[ℂ] H where
  toFun := permHFun σ
  invFun := permHInvFun σ
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  left_inv x := lp.ext (funext fun k => by simp [permHFun, permHInvFun])
  right_inv x := lp.ext (funext fun k => by simp [permHFun, permHInvFun])
  norm_map' x := by
    change ‖permHFun σ x‖ = ‖x‖
    refine eq_of_norm_sq_eq x (permHFun σ x) ?_
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact Equiv.tsum_eq σ.symm (fun k => ‖x k‖ ^ 2)

@[simp] lemma permH_apply (σ : ℕ ≃ ℕ) (x : H) (k : ℕ) :
    permH σ x k = x (σ.symm k) := rfl

lemma permH_basisH (σ : ℕ ≃ ℕ) (i : ℕ) :
    permH σ (basisH i) = basisH (σ i) := by
  apply lp.ext; funext k
  rw [permH_apply, basisH_apply, basisH_apply]
  by_cases h : k = σ i
  · subst h; simp
  · have h' : σ.symm k ≠ i := fun heq => h (by rw [← heq, σ.apply_symm_apply])
    simp [h, h']

lemma repH2_permH (σ : ℕ ≃ ℕ) (A : H2) (i j : ℕ) :
    repH2 (permH σ) A (i, j) = A (σ.symm i, σ.symm j) := by
  change rightAct (permH σ) (leftAct (permH σ) A) (i, j) = _
  rw [rightAct_apply, permH_apply, col_apply, swapH2_apply, leftAct_apply, permH_apply, col_apply]

lemma repH2_permH_basisH2 (σ : ℕ ≃ ℕ) (i j : ℕ) :
    repH2 (permH σ) (basisH2 i j) = basisH2 (σ i) (σ j) := by
  apply lp.ext; funext ⟨p, q⟩
  rw [repH2_basisH2, permH_basisH, permH_basisH]
  simp only [basisH_apply, basisH2_apply, Prod.mk.injEq]
  by_cases hp : p = σ i <;> by_cases hq : q = σ j <;> simp [hp, hq]

noncomputable def hadamardFun (i j : ℕ) (x : H) (k : ℕ) : ℂ :=
  if k = i then ((Real.sqrt 2 : ℂ)⁻¹) * (x i + x j)
  else if k = j then ((Real.sqrt 2 : ℂ)⁻¹) * (x i - x j)
  else x k

lemma complex_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

lemma hadamardFun_mem (i j : ℕ) (hij : i ≠ j) (x : H) :
    Memℓp (hadamardFun i j x) 2 ∧ ∑' k : ℕ, ‖hadamardFun i j x k‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx := lp_summable_norm_sq x
  let S : Finset ℕ := {i, j}
  have hS_diff : ∀ k ∉ S, ‖hadamardFun i j x k‖ ^ 2 = ‖x k‖ ^ 2 := by
    intro k hk
    have hki : k ≠ i := fun h => hk (by simp [S, h])
    have hkj : k ≠ j := fun h => hk (by simp [S, h])
    simp [hadamardFun, hki, hkj]
  have hsum_outside : Summable fun k : ℕ => if k ∈ S then 0 else ‖hadamardFun i j x k‖ ^ 2 := by
    have h_eq : (fun k : ℕ => if k ∈ S then 0 else ‖hadamardFun i j x k‖ ^ 2) =
        fun k => if k ∈ S then 0 else ‖x k‖ ^ 2 := by
      ext k
      split_ifs with hk
      · rfl
      · exact hS_diff k hk
    rw [h_eq]
    exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hx
  have hsum_full : Summable fun k : ℕ => ‖hadamardFun i j x k‖ ^ 2 := by
    have hfin : Summable fun k : ℕ => if k ∈ S then ‖hadamardFun i j x k‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := S) fun k hk => if_neg hk
    have heq : (fun k : ℕ => ‖hadamardFun i j x k‖ ^ 2) =
        fun k => (if k ∈ S then ‖hadamardFun i j x k‖ ^ 2 else 0) +
          (if k ∈ S then 0 else ‖hadamardFun i j x k‖ ^ 2) := by
      ext k; split_ifs <;> ring
    rw [heq]
    exact hfin.add hsum_outside
  refine ⟨memℓp_of_summable_norm_sq hsum_full, ?_⟩
  rw [tsum_eq_sum_add_tsum_ite S (fun k => sq_nonneg _) hsum_full, lp_norm_sq_eq_tsum x,
    tsum_eq_sum_add_tsum_ite S (fun k => sq_nonneg _) hx]
  have h_out_eq : (∑' k : ℕ, if k ∈ S then 0 else ‖hadamardFun i j x k‖ ^ 2) =
      ∑' k : ℕ, if k ∈ S then 0 else ‖x k‖ ^ 2 := by
    refine tsum_congr fun k => ?_
    split_ifs with hk
    · rfl
    · exact hS_diff k hk
  have h_in_eq : ∑ k ∈ S, ‖hadamardFun i j x k‖ ^ 2 = ∑ k ∈ S, ‖x k‖ ^ 2 := by
    rw [Finset.sum_pair hij, Finset.sum_pair hij]
    dsimp [hadamardFun]
    simp only [↓reduceIte, hij.symm]
    rw [norm_inv_sqrt2_mul_sq, norm_inv_sqrt2_mul_sq]
    linarith [complex_parallelogram (x i) (x j)]
  rw [h_out_eq, h_in_eq]

noncomputable def hadamard2Fun (i j : ℕ) (hij : i ≠ j) (x : H) : H :=
  ⟨hadamardFun i j x, (hadamardFun_mem i j hij x).1⟩

lemma hadamard2Fun_invol (i j : ℕ) (hij : i ≠ j) (x : H) :
    hadamard2Fun i j hij (hadamard2Fun i j hij x) = x := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [← mul_inv, ← pow_two, hsqrt, one_div]
  apply lp.ext; funext k
  change hadamardFun i j (hadamard2Fun i j hij x) k = x k
  have hi : hadamard2Fun i j hij x i = ((Real.sqrt 2 : ℂ)⁻¹) * (x i + x j) := by
    change hadamardFun i j x i = _; simp [hadamardFun]
  have hj : hadamard2Fun i j hij x j = ((Real.sqrt 2 : ℂ)⁻¹) * (x i - x j) := by
    change hadamardFun i j x j = _; simp [hadamardFun, hij.symm]
  change (if k = i then ((Real.sqrt 2 : ℂ)⁻¹) * (hadamard2Fun i j hij x i + hadamard2Fun i j hij x j)
    else if k = j then ((Real.sqrt 2 : ℂ)⁻¹) * (hadamard2Fun i j hij x i - hadamard2Fun i j hij x j)
    else hadamard2Fun i j hij x k) = x k
  by_cases hki : k = i
  · subst hki; rw [if_pos rfl, hi, hj]
    calc ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (x k + x j) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (x k - x j))
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * ((x k + x j) + (x k - x j)) := by ring
      _ = (1 / 2 : ℂ) * ((x k + x j) + (x k - x j)) := by rw [hsq2]
      _ = x k := by ring
  · by_cases hkj : k = j
    · subst hkj; rw [if_neg hki, if_pos rfl, hi, hj]
      calc ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (x i + x k) -
            ((Real.sqrt 2 : ℂ)⁻¹) * (x i - x k))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * ((x i + x k) - (x i - x k)) := by ring
        _ = (1 / 2 : ℂ) * ((x i + x k) - (x i - x k)) := by rw [hsq2]
        _ = x k := by ring
    · rw [if_neg hki, if_neg hkj]
      change hadamardFun i j x k = x k
      simp [hadamardFun, hki, hkj]

noncomputable def hadamard2 (i j : ℕ) (hij : i ≠ j) : H ≃ₗᵢ[ℂ] H where
  toFun := hadamard2Fun i j hij
  invFun := hadamard2Fun i j hij
  map_add' x y := by
    apply lp.ext; funext k
    change hadamardFun i j (x + y) k = hadamardFun i j x k + hadamardFun i j y k
    unfold hadamardFun
    have hxy : ∀ m : ℕ, (x + y) m = x m + y m := fun _ => rfl
    simp only [hxy]
    split_ifs <;> ring
  map_smul' c x := by
    apply lp.ext; funext k
    change hadamardFun i j (c • x) k = c * hadamardFun i j x k
    unfold hadamardFun
    have hcx : ∀ m : ℕ, (c • x) m = c * x m := fun _ => rfl
    simp only [hcx]
    split_ifs <;> ring
  left_inv := hadamard2Fun_invol i j hij
  right_inv := hadamard2Fun_invol i j hij
  norm_map' x := by
    change ‖hadamard2Fun i j hij x‖ = ‖x‖
    refine eq_of_norm_sq_eq x (hadamard2Fun i j hij x) ?_
    rw [lp_norm_sq_eq_tsum]
    exact (hadamardFun_mem i j hij x).2

@[simp] lemma hadamard2_apply (i j : ℕ) (hij : i ≠ j) (x : H) (k : ℕ) :
    hadamard2 i j hij x k = hadamardFun i j x k := rfl

lemma hadamard2_basisH_fst (i j : ℕ) (hij : i ≠ j) (k : ℕ) :
    hadamard2 i j hij (basisH i) k =
      if k = i then ((Real.sqrt 2 : ℂ)⁻¹)
      else if k = j then ((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by
  rw [hadamard2_apply]
  dsimp [hadamardFun]
  by_cases h1 : k = i
  · subst h1; simp [hij, hij.symm]
  · by_cases h2 : k = j
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2]

lemma repH2_hadamard2_diag (i j : ℕ) (hij : i ≠ j) (A : H2) :
    repH2 (hadamard2 i j hij) A (i, i) =
      (1 / 2 : ℂ) * (A (i, i) + A (j, i) + A (i, j) + A (j, j)) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [← mul_inv, ← pow_two, hsqrt, one_div]
  change rightAct (hadamard2 i j hij) (leftAct (hadamard2 i j hij) A) (i, i) = _
  have h1 : rightAct (hadamard2 i j hij) (leftAct (hadamard2 i j hij) A) (i, i) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (leftAct (hadamard2 i j hij) A (i, i) +
        leftAct (hadamard2 i j hij) A (i, j)) := by
    rw [rightAct_apply, hadamard2_apply]
    dsimp [hadamardFun]
    rw [if_pos rfl]
  have h2 : leftAct (hadamard2 i j hij) A (i, i) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (A (i, i) + A (j, i)) := by
    rw [leftAct_apply, hadamard2_apply]
    dsimp [hadamardFun]
    rw [if_pos rfl]
  have h3 : leftAct (hadamard2 i j hij) A (i, j) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (A (i, j) + A (j, j)) := by
    rw [leftAct_apply, hadamard2_apply]
    dsimp [hadamardFun]
    rw [if_pos rfl]
  rw [h1, h2, h3]
  calc ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (A (i, i) + A (j, i)) +
        ((Real.sqrt 2 : ℂ)⁻¹) * (A (i, j) + A (j, j)))
      = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
          (A (i, i) + A (j, i) + A (i, j) + A (j, j)) := by ring
    _ = (1 / 2 : ℂ) * (A (i, i) + A (j, i) + A (i, j) + A (j, j)) := by rw [hsq2]

lemma repH2_hadamard2_basis (i j : ℕ) (hij : i ≠ j) :
    repH2 (hadamard2 i j hij) (basisH2 i i) =
      (1 / 2 : ℂ) • (basisH2 i i + basisH2 i j + basisH2 j i + basisH2 j j) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [← mul_inv, ← pow_two, hsqrt, one_div]
  apply lp.ext; funext ⟨p, q⟩
  change repH2 (hadamard2 i j hij) (basisH2 i i) (p, q) =
    (1 / 2 : ℂ) * (basisH2 i i (p, q) + basisH2 i j (p, q) +
      basisH2 j i (p, q) + basisH2 j j (p, q))
  rw [repH2_basisH2, hadamard2_basisH_fst, hadamard2_basisH_fst]
  simp only [basisH2_apply, Prod.mk.injEq]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hqi : q = i <;> by_cases hqj : q = j <;>
    simp [hpi, hpj, hqi, hqj, hij, hij.symm, hsq2]

/-! ### Topological irreducibility of `SymSub` and `piRep` -/

lemma basisH2_diag_mem (i : ℕ) : basisH2 i i ∈ SymSub := by
  intro a b
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

lemma basisH2_symOff_mem (i j : ℕ) : basisH2 i j + basisH2 j i ∈ SymSub := by
  intro a b
  simp only [lp.coeFn_add, Pi.add_apply, basisH2_apply, Prod.mk.injEq]
  have c1 : (if b = j ∧ a = i then (1 : ℂ) else 0) = if a = i ∧ b = j then 1 else 0 := by
    by_cases h : a = i ∧ b = j
    · simp [h, h.1, h.2]
    · have h' : ¬(b = j ∧ a = i) := fun x => h ⟨x.2, x.1⟩
      simp [h, h']
  have c2 : (if b = i ∧ a = j then (1 : ℂ) else 0) = if a = j ∧ b = i then 1 else 0 := by
    by_cases h : a = j ∧ b = i
    · simp [h, h.1, h.2]
    · have h' : ¬(b = i ∧ a = j) := fun x => h ⟨x.2, x.1⟩
      simp [h, h']
  rw [c1, c2, add_comm]

lemma repSym_irreducible (W : Submodule ℂ H) (hW_closed : IsClosed (W : Set H))
    (hW_inv : ∀ (U : H ≃ₗᵢ[ℂ] H) (x : H), x ∈ W → piRep U x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  let W₀ : Submodule ℂ SymSub := W.comap symSubEquivH.toLinearMap
  have hW₀_closed : IsClosed (W₀ : Set SymSub) :=
    hW_closed.preimage symSubEquivH.continuous
  have hW₀_inv : ∀ (U : H ≃ₗᵢ[ℂ] H) (A : SymSub), A ∈ W₀ → repSym U A ∈ W₀ := by
    intro U A hA
    change symSubEquivH (repSym U A) ∈ W
    have heq : symSubEquivH (repSym U A) = piRep U (symSubEquivH A) := by
      dsimp [piRep]; simp
    rw [heq]
    exact hW_inv U (symSubEquivH A) hA
  have hW₀_ne : W₀ ≠ ⊥ := by
    intro h0
    apply hbot
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx₀ : symSubEquivH.symm x ∈ W₀ := by
      change symSubEquivH (symSubEquivH.symm x) ∈ W
      simpa using hx
    rw [h0, Submodule.mem_bot] at hx₀
    have := congrArg symSubEquivH hx₀
    simpa using this
  obtain ⟨A₀, hA₀_mem, hA₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀_ne
  have hA₀_entry : ∃ i₀ j₀ : ℕ, A₀.1 (i₀, j₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA₀_ne
    apply Subtype.ext; apply lp.ext; funext ⟨i, j⟩
    exact hall i j
  obtain ⟨i₀, j₀, hij0⟩ := hA₀_entry
  have hdiag_nz : ∃ (m : ℕ) (B : SymSub), B ∈ W₀ ∧ B.1 (m, m) ≠ 0 := by
    by_cases h1 : A₀.1 (i₀, i₀) ≠ 0
    · exact ⟨i₀, A₀, hA₀_mem, h1⟩
    by_cases h2 : A₀.1 (j₀, j₀) ≠ 0
    · exact ⟨j₀, A₀, hA₀_mem, h2⟩
    push Not at h1 h2
    have hij : i₀ ≠ j₀ := by
      rintro rfl; exact hij0 h1
    refine ⟨i₀, repSym (hadamard2 i₀ j₀ hij) A₀, hW₀_inv _ A₀ hA₀_mem, ?_⟩
    change repH2 (hadamard2 i₀ j₀ hij) A₀.1 (i₀, i₀) ≠ 0
    rw [repH2_hadamard2_diag, h1, h2, A₀.2 j₀ i₀]
    have hmul : (1 / 2 : ℂ) * (0 + A₀.1 (i₀, j₀) + A₀.1 (i₀, j₀) + 0) = A₀.1 (i₀, j₀) := by ring
    rw [hmul]
    exact hij0
  obtain ⟨m, B, hB_mem, hB_nz⟩ := hdiag_nz
  let D : ℂ → (H ≃ₗᵢ[ℂ] H) := fun c =>
    if hc : ‖c‖ = 1 then diagPhase (fun k => if k = m then 1 else c)
      (fun k => by split_ifs <;> simp [hc])
    else LinearIsometryEquiv.refl ℂ H
  have hD_apply : ∀ (c : ℂ) (hc : ‖c‖ = 1) (A : H2) (i j : ℕ),
      repH2 (D c) A (i, j) =
        (if i = m then 1 else c) * (if j = m then 1 else c) * A (i, j) := by
    intro c hc A i j
    dsimp [D]
    rw [dif_pos hc, repH2_diagPhase]
  let P : SymSub := (1 / 4 : ℂ) •
    (repSym (D 1) B + repSym (D (-1)) B + repSym (D Complex.I) B + repSym (D (-Complex.I)) B)
  have hP_mem : P ∈ W₀ := by
    refine W₀.smul_mem _ ?_
    refine W₀.add_mem (W₀.add_mem (W₀.add_mem ?_ ?_) ?_) ?_ <;> exact hW₀_inv _ B hB_mem
  have hP_eq : P = B.1 (m, m) • ⟨basisH2 m m, basisH2_diag_mem m⟩ := by
    apply Subtype.ext; apply lp.ext; funext ⟨i, j⟩
    change (1 / 4 : ℂ) * (repH2 (D 1) B.1 (i, j) + repH2 (D (-1)) B.1 (i, j) +
      repH2 (D Complex.I) B.1 (i, j) + repH2 (D (-Complex.I)) B.1 (i, j)) =
      B.1 (m, m) * basisH2 m m (i, j)
    rw [hD_apply 1 (by simp), hD_apply (-1) (by simp),
      hD_apply Complex.I (by simp), hD_apply (-Complex.I) (by simp)]
    simp only [basisH2_apply, Prod.mk.injEq]
    by_cases hi : i = m <;> by_cases hj : j = m
    · subst hi; subst hj; simp; ring
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj]
  have hdiag_m : (⟨basisH2 m m, basisH2_diag_mem m⟩ : SymSub) ∈ W₀ := by
    have hs : (B.1 (m, m))⁻¹ • P = ⟨basisH2 m m, basisH2_diag_mem m⟩ := by
      rw [hP_eq, smul_smul, inv_mul_cancel₀ hB_nz, one_smul]
    rw [← hs]
    exact W₀.smul_mem _ hP_mem
  have hdiag_all : ∀ k : ℕ, (⟨basisH2 k k, basisH2_diag_mem k⟩ : SymSub) ∈ W₀ := by
    intro k
    have hact : repSym (permH (Equiv.swap m k)) ⟨basisH2 m m, basisH2_diag_mem m⟩ =
        ⟨basisH2 k k, basisH2_diag_mem k⟩ := by
      apply Subtype.ext; apply lp.ext; funext ⟨a, b⟩
      change repH2 (permH (Equiv.swap m k)) (basisH2 m m) (a, b) = basisH2 k k (a, b)
      rw [repH2_permH_basisH2, Equiv.swap_apply_left]
    rw [← hact]
    exact hW₀_inv _ _ hdiag_m
  have hoff_all : ∀ i j : ℕ, (⟨basisH2 i j + basisH2 j i, basisH2_symOff_mem i j⟩ : SymSub) ∈ W₀ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : (⟨basisH2 i i + basisH2 i i, basisH2_symOff_mem i i⟩ : SymSub) =
          (2 : ℂ) • ⟨basisH2 i i, basisH2_diag_mem i⟩ := by
        apply Subtype.ext; apply lp.ext; funext ⟨a, b⟩
        change basisH2 i i (a, b) + basisH2 i i (a, b) = (2 : ℂ) * basisH2 i i (a, b)
        ring
      rw [heq]
      exact W₀.smul_mem _ (hdiag_all i)
    · have hhad : repSym (hadamard2 i j hij) ⟨basisH2 i i, basisH2_diag_mem i⟩ =
          (1 / 2 : ℂ) • (⟨basisH2 i i, basisH2_diag_mem i⟩ +
            ⟨basisH2 i j + basisH2 j i, basisH2_symOff_mem i j⟩ +
            ⟨basisH2 j j, basisH2_diag_mem j⟩) := by
        apply Subtype.ext; apply lp.ext; funext ⟨a, b⟩
        change repH2 (hadamard2 i j hij) (basisH2 i i) (a, b) =
          (1 / 2 : ℂ) * (basisH2 i i (a, b) + (basisH2 i j (a, b) + basisH2 j i (a, b)) +
            basisH2 j j (a, b))
        rw [repH2_hadamard2_basis]
        simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hsum_mem : (⟨basisH2 i i, basisH2_diag_mem i⟩ +
          ⟨basisH2 i j + basisH2 j i, basisH2_symOff_mem i j⟩ +
          ⟨basisH2 j j, basisH2_diag_mem j⟩ : SymSub) ∈ W₀ := by
        have h1 := hW₀_inv (hadamard2 i j hij) _ (hdiag_all i)
        rw [hhad] at h1
        have h2 := W₀.smul_mem (2 : ℂ) h1
        rwa [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul] at h2
      have hsub : (⟨basisH2 i j + basisH2 j i, basisH2_symOff_mem i j⟩ : SymSub) =
          (⟨basisH2 i i, basisH2_diag_mem i⟩ +
            ⟨basisH2 i j + basisH2 j i, basisH2_symOff_mem i j⟩ +
            ⟨basisH2 j j, basisH2_diag_mem j⟩) -
            ⟨basisH2 i i, basisH2_diag_mem i⟩ - ⟨basisH2 j j, basisH2_diag_mem j⟩ := by
        abel
      rw [hsub]
      exact W₀.sub_mem (W₀.sub_mem hsum_mem (hdiag_all i)) (hdiag_all j)
  have hW₀_top : W₀ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro A
    change A ∈ (W₀ : Set SymSub)
    rw [← hW₀_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := h2_approx A.1 hε
    let S : Finset (ℕ × ℕ) := S₀ ∪ S₀.image Prod.swap
    have hS_sym : ∀ p : ℕ × ℕ, p ∈ S → p.swap ∈ S := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_left _ hq
    let A_S : SymSub := ∑ p ∈ S,
      ((1 / 2 : ℂ) * A.1 p) • ⟨basisH2 p.1 p.2 + basisH2 p.2 p.1, basisH2_symOff_mem p.1 p.2⟩
    have hA_S_mem : A_S ∈ W₀ :=
      W₀.sum_mem fun p _ => W₀.smul_mem _ (hoff_all p.1 p.2)
    have hA_S_val : A_S.1 = ∑ p ∈ S, A.1 p • basisH2 p.1 p.2 := by
      have hswap_sum : ∑ p ∈ S, ((1 / 2 : ℂ) * A.1 p) • basisH2 p.2 p.1 =
          ∑ p ∈ S, ((1 / 2 : ℂ) * A.1 p) • basisH2 p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => p.swap) (fun p hp => hS_sym p hp)
          (fun _ _ _ _ h => Prod.swap_inj.mp h)
          (fun p hp => ⟨p.swap, hS_sym p hp, Prod.swap_swap p⟩)
          (fun p _ => ?_)
        rcases p with ⟨a, b⟩
        dsimp only
        have hs : A.1 (a, b) = A.1 (b, a) := A.2 a b
        change ((1 / 2 : ℂ) * A.1 (a, b)) • basisH2 b a =
          ((1 / 2 : ℂ) * A.1 (b, a)) • basisH2 b a
        rw [hs]
      have h_coe : A_S.1 = ∑ p ∈ S,
          ((1 / 2 : ℂ) * A.1 p) • (basisH2 p.1 p.2 + basisH2 p.2 p.1) := by
        dsimp [A_S]
        rw [AddSubmonoidClass.coe_finsetSum]
      rw [h_coe]
      simp_rw [smul_add, Finset.sum_add_distrib, hswap_sum, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      ring
    have h_dist_lt : dist A A_S < ε := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖A.1 - A_S.1‖ < ε
      rw [hA_S_val]
      have hsub_norm : ‖A.1 - ∑ p ∈ S, A.1 p • basisH2 p.1 p.2‖ ^ 2 ≤
          ‖A.1 - ∑ p ∈ S₀, A.1 p • basisH2 p.1 p.2‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        have hdiff : ∀ (T : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
            (A.1 - ∑ p ∈ T, A.1 p • basisH2 p.1 p.2) q = if q ∈ T then 0 else A.1 q := by
          intro T q
          simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, basisH2_apply']
          by_cases hq : q ∈ T
          · rw [Finset.sum_eq_single q (fun p _ hpq => by rw [if_neg hpq.symm, mul_zero])
              (fun h => absurd hq h), if_pos rfl, mul_one, sub_self, if_pos hq]
          · rw [Finset.sum_eq_zero fun p hp => by
                have hpq : q ≠ p := fun h => hq (h ▸ hp)
                rw [if_neg hpq, mul_zero], sub_zero, if_neg hq]
        have hs1 : Summable fun q : ℕ × ℕ =>
            ‖(A.1 - ∑ p ∈ S, A.1 p • basisH2 p.1 p.2) q‖ ^ 2 := lp_summable_norm_sq _
        have hs2 : Summable fun q : ℕ × ℕ =>
            ‖(A.1 - ∑ p ∈ S₀, A.1 p • basisH2 p.1 p.2) q‖ ^ 2 := lp_summable_norm_sq _
        refine Summable.tsum_le_tsum (fun q => ?_) hs1 hs2
        rw [hdiff S q, hdiff S₀ q]
        by_cases hq0 : q ∈ S₀
        · have hq : q ∈ S := Finset.mem_union_left _ hq0
          simp [hq, hq0]
        · split_ifs <;> simp [sq_nonneg]
      have h_le : ‖A.1 - ∑ p ∈ S, A.1 p • basisH2 p.1 p.2‖ ≤
          ‖A.1 - ∑ p ∈ S₀, A.1 p • basisH2 p.1 p.2‖ := by
        nlinarith [norm_nonneg (A.1 - ∑ p ∈ S, A.1 p • basisH2 p.1 p.2),
          norm_nonneg (A.1 - ∑ p ∈ S₀, A.1 p • basisH2 p.1 p.2)]
      exact h_le.trans_lt hS₀
    exact ⟨A_S, hA_S_mem, h_dist_lt⟩
  rw [Submodule.eq_top_iff']
  intro x
  have hx₀ : symSubEquivH.symm x ∈ W₀ := hW₀_top ▸ Submodule.mem_top
  change symSubEquivH (symSubEquivH.symm x) ∈ W at hx₀
  simpa using hx₀

/-! ### Non-closed projective orbit: `v₀ = ∑ 2^{-(k+1)} e_k ⊗ e_k`, `w₀ = ∑ 2^{-(k+1)} e_{k+1} ⊗ e_{k+1}` -/

noncomputable def aSeq (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)

lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by dsimp [aSeq]; positivity

lemma aSeq_sq_eq (k : ℕ) : (aSeq k) ^ 2 = (4 : ℝ)⁻¹ ^ (k + 1) := by
  dsimp [aSeq]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma aSeq_sq_summable : Summable fun k : ℕ => (aSeq k) ^ 2 := by
  have h : Summable fun k : ℕ => (4 : ℝ)⁻¹ ^ (k + 1) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).comp_injective Nat.succ_injective
  simpa [Function.comp_apply, aSeq_sq_eq] using h

lemma v0_mem : Memℓp (fun p : ℕ × ℕ => if p.1 = p.2 then (aSeq p.1 : ℂ) else 0) 2 := by
  refine memℓp_of_summable_norm_sq ?_
  refine (summable_prod_of_split ?_ ?_ ?_).1
  · have heq : (fun i : ℕ => ‖(if i = i then (aSeq i : ℂ) else 0)‖ ^ 2) = fun i => (aSeq i) ^ 2 := by
      ext i
      simp [Complex.norm_real, Real.norm_of_nonneg (aSeq_pos i).le]
    rw [heq]
    exact aSeq_sq_summable
  · have h0 : (fun q : StrictPair => ‖(if q.1.1 = q.1.2 then (aSeq q.1.1 : ℂ) else 0)‖ ^ 2) = 0 := by
      ext ⟨⟨i, j⟩, hij⟩; simp [hij.ne]
    rw [h0]; exact summable_zero
  · have h0 : (fun q : StrictPair => ‖(if q.1.2 = q.1.1 then (aSeq q.1.2 : ℂ) else 0)‖ ^ 2) = 0 := by
      ext ⟨⟨i, j⟩, hij⟩; simp [hij.ne']
    rw [h0]; exact summable_zero

lemma w0_mem :
    Memℓp (fun p : ℕ × ℕ => if p.1 = p.2 ∧ 0 < p.1 then (aSeq (p.1 - 1) : ℂ) else 0) 2 := by
  refine memℓp_of_summable_norm_sq ?_
  refine (summable_prod_of_split ?_ ?_ ?_).1
  · have heq : (fun i : ℕ =>
        ‖(if i = i ∧ 0 < i then (aSeq (i - 1) : ℂ) else 0)‖ ^ 2) =
        fun i => if i = 0 then 0 else (aSeq (i - 1)) ^ 2 := by
      ext i
      rcases i with _ | k
      · simp
      · simp [Complex.norm_real, Real.norm_of_nonneg (aSeq_pos k).le]
    rw [heq]
    have hshift : Summable (fun k : ℕ => (aSeq k) ^ 2) := aSeq_sq_summable
    have hsucc : Summable (fun i : ℕ => if i = 0 then (0 : ℝ) else (aSeq (i - 1)) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      simpa using hshift
    exact hsucc
  · have h0 : (fun q : StrictPair =>
        ‖(if q.1.1 = q.1.2 ∧ 0 < q.1.1 then (aSeq (q.1.1 - 1) : ℂ) else 0)‖ ^ 2) = 0 := by
      ext ⟨⟨i, j⟩, hij⟩; simp [hij.ne]
    rw [h0]; exact summable_zero
  · have h0 : (fun q : StrictPair =>
        ‖(if q.1.2 = q.1.1 ∧ 0 < q.1.2 then (aSeq (q.1.2 - 1) : ℂ) else 0)‖ ^ 2) = 0 := by
      ext ⟨⟨i, j⟩, hij⟩; simp [hij.ne']
    rw [h0]; exact summable_zero

noncomputable def v0Vec : H2 :=
  ⟨fun p : ℕ × ℕ => if p.1 = p.2 then (aSeq p.1 : ℂ) else 0, v0_mem⟩

noncomputable def w0Vec : H2 :=
  ⟨fun p : ℕ × ℕ => if p.1 = p.2 ∧ 0 < p.1 then (aSeq (p.1 - 1) : ℂ) else 0, w0_mem⟩

lemma v0Vec_sym : v0Vec ∈ SymSub := by
  intro i j; dsimp [v0Vec]; by_cases h : i = j <;> simp [h, eq_comm]

lemma w0Vec_sym : w0Vec ∈ SymSub := by
  intro i j; dsimp [w0Vec]; by_cases h : i = j <;> simp [h, eq_comm]

noncomputable def v0Sym : SymSub := ⟨v0Vec, v0Vec_sym⟩
noncomputable def w0Sym : SymSub := ⟨w0Vec, w0Vec_sym⟩

lemma v0Sym_ne_zero : v0Sym ≠ 0 := by
  intro h
  have := congrArg (fun x : SymSub => x.1 (0, 0)) h
  dsimp [v0Sym, v0Vec] at this
  have hpos := aSeq_pos 0
  have : (aSeq 0 : ℂ) = 0 := by simpa using this
  exact hpos.ne' (Complex.ofReal_eq_zero.mp this)

lemma w0Sym_ne_zero : w0Sym ≠ 0 := by
  intro h
  have := congrArg (fun x : SymSub => x.1 (1, 1)) h
  dsimp [w0Sym, w0Vec] at this
  have hpos := aSeq_pos 0
  have : (aSeq 0 : ℂ) = 0 := by simpa using this
  exact hpos.ne' (Complex.ofReal_eq_zero.mp this)

def cycPerm (N : ℕ) : ℕ ≃ ℕ where
  toFun k := if k < N then k + 1 else if k = N then 0 else k
  invFun k := if N = 0 then k else if k = 0 then N else if k ≤ N then k - 1 else k
  left_inv k := by
    by_cases hN : N = 0
    · subst hN; dsimp; split_ifs <;> omega
    · dsimp; rw [if_neg hN]
      by_cases hk : k < N
      · rw [if_pos hk, if_neg (Nat.succ_ne_zero k), if_pos (by omega : k + 1 ≤ N)]; omega
      · rw [if_neg hk]
        by_cases hke : k = N
        · subst hke; simp [hN]
        · rw [if_neg hke, if_neg (by omega : k ≠ 0), if_neg (by omega : ¬(k ≤ N))]
  right_inv k := by
    by_cases hN : N = 0
    · subst hN; dsimp; split_ifs <;> omega
    · dsimp; rw [if_neg hN]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkN : k ≤ N
        · rw [if_neg hk0, if_pos hkN]
          have hlt : k - 1 < N := by omega
          rw [if_pos hlt]
          omega
        · rw [if_neg hk0, if_neg hkN]
          split_ifs <;> omega

lemma repH2_cycPerm_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ‖repH2 (permH (cycPerm N)) v0Vec - w0Vec‖ < ε := by
  have htend : Filter.Tendsto (fun N : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1))
      Filter.atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul (4 / 3 : ℝ)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
  let N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  refine ⟨N, ?_⟩
  have h_bound_sq : ‖repH2 (permH (cycPerm N)) v0Vec - w0Vec‖ ^ 2 ≤
      (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1) := by
    rw [lp_norm_sq_eq_tsum]
    obtain ⟨hdiag, _, _, hsplit⟩ := summable_split_of_prod
      (lp_summable_norm_sq (repH2 (permH (cycPerm N)) v0Vec - w0Vec))
    have hup0_pt : ∀ q : StrictPair, ‖(repH2 (permH (cycPerm N)) v0Vec - w0Vec) q.1‖ ^ 2 = 0 := by
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖repH2 (permH (cycPerm N)) v0Vec (i, j) - w0Vec (i, j)‖ ^ 2 = 0
      rw [repH2_permH]
      dsimp [v0Vec, w0Vec]
      rw [if_neg ((cycPerm N).symm.injective.ne hij.ne), if_neg (fun h => hij.ne h.1),
        sub_zero, norm_zero, zero_pow two_ne_zero]
    have hup0 : (∑' q : StrictPair, ‖(repH2 (permH (cycPerm N)) v0Vec - w0Vec) q.1‖ ^ 2) = 0 := by
      rw [tsum_eq_sum (s := ∅) fun q _ => hup0_pt q]; simp
    have hlo0_pt : ∀ q : StrictPair,
        ‖(repH2 (permH (cycPerm N)) v0Vec - w0Vec) (q.1.2, q.1.1)‖ ^ 2 = 0 := by
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖repH2 (permH (cycPerm N)) v0Vec (j, i) - w0Vec (j, i)‖ ^ 2 = 0
      rw [repH2_permH]
      dsimp [v0Vec, w0Vec]
      rw [if_neg ((cycPerm N).symm.injective.ne hij.ne'), if_neg (fun h => hij.ne' h.1),
        sub_zero, norm_zero, zero_pow two_ne_zero]
    have hlo0 : (∑' q : StrictPair,
        ‖(repH2 (permH (cycPerm N)) v0Vec - w0Vec) (q.1.2, q.1.1)‖ ^ 2) = 0 := by
      rw [tsum_eq_sum (s := ∅) fun q _ => hlo0_pt q]; simp
    rw [hsplit, hup0, hlo0, add_zero, add_zero]
    let g : ℕ → ℝ := fun i =>
      if i = 0 then (4 : ℝ)⁻¹ ^ (N + 1)
      else if i ≤ N then 0
      else (4 : ℝ)⁻¹ ^ (i + 1)
    have h4nn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
    have hg_nn : ∀ i : ℕ, 0 ≤ g i := fun i => by
      dsimp [g]; by_cases hi0 : i = 0 <;> by_cases hiN : i ≤ N <;> simp [hi0, hiN] <;>
        exact pow_nonneg h4nn _
    have hg_sum : Summable g := by
      have hg_le : ∀ i, g i ≤ (4 : ℝ)⁻¹ ^ (N + 1) * (if i = 0 then 1 else 0) +
          (if i ≤ N then 0 else (4 : ℝ)⁻¹ ^ (i + 1)) := by
        intro i; dsimp [g]; split_ifs <;> linarith [pow_nonneg h4nn (i + 1)]
      have hgeom : Summable fun i : ℕ => (4 : ℝ)⁻¹ ^ (i + 1) := by
        simpa [aSeq_sq_eq] using aSeq_sq_summable
      have hfin : Summable fun i : ℕ => (4 : ℝ)⁻¹ ^ (N + 1) * (if i = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun i hi => by
          simp [Finset.mem_singleton.not.mp hi]
      have htail : Summable fun i : ℕ => if i ≤ N then (0 : ℝ) else (4 : ℝ)⁻¹ ^ (i + 1) :=
        Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact pow_nonneg h4nn _])
          (fun i => by split_ifs <;> [exact pow_nonneg h4nn _; exact le_rfl]) hgeom
      exact Summable.of_nonneg_of_le hg_nn hg_le (hfin.add htail)
    have hdiag_le : ∀ i : ℕ, ‖(repH2 (permH (cycPerm N)) v0Vec - w0Vec) (i, i)‖ ^ 2 ≤ g i := by
      intro i
      change ‖repH2 (permH (cycPerm N)) v0Vec (i, i) - w0Vec (i, i)‖ ^ 2 ≤ g i
      rw [repH2_permH]
      dsimp [v0Vec, w0Vec, g]
      have hN0 : N ≠ 0 := by omega
      have hsymm0 : (cycPerm N).symm 0 = N := by
        change (cycPerm N).invFun 0 = N
        dsimp [cycPerm]; simp [hN0]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hsymm0]
        simp [Complex.norm_real, Real.norm_of_nonneg (aSeq_pos N).le, aSeq_sq_eq]
      · by_cases hiN : i ≤ N
        · have hsymm_i : (cycPerm N).symm i = i - 1 := by
            change (cycPerm N).invFun i = i - 1
            dsimp [cycPerm]; simp [hN0, hi0, hiN]
          rw [hsymm_i]
          have hpos : 0 < i := Nat.pos_of_ne_zero hi0
          simp [hi0, hiN, hpos]
        · have hsymm_i : (cycPerm N).symm i = i := by
            change (cycPerm N).invFun i = i
            dsimp [cycPerm]; simp [hN0, hi0, hiN]
          rw [hsymm_i]
          have hpos : 0 < i := Nat.pos_of_ne_zero hi0
          have hdiff : (aSeq i : ℂ) - (aSeq (i - 1) : ℂ) = -(aSeq i : ℂ) := by
            have har : aSeq (i - 1) = 2 * aSeq i := by
              dsimp [aSeq]
              rw [show i - 1 + 1 = i by omega, pow_succ]
              ring
            rw [← Complex.ofReal_sub, har]
            push_cast; ring
          rw [if_pos rfl, if_pos ⟨rfl, hpos⟩, hdiff, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (aSeq_pos i).le, aSeq_sq_eq]
          simp [hi0, hiN]
    have htsum_le := Summable.tsum_le_tsum hdiag_le hdiag hg_sum
    have hg_eval : ∑' i : ℕ, g i = (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1) := by
      have hsplit1 := tsum_eq_sum_add_tsum_ite ({0} : Finset ℕ) hg_nn hg_sum
      have h0 : ∑ i ∈ ({0} : Finset ℕ), g i = (4 : ℝ)⁻¹ ^ (N + 1) := by simp [g]
      have hrest : (∑' i : ℕ, if i ∈ ({0} : Finset ℕ) then 0 else g i) =
          ∑' m : ℕ, (4 : ℝ)⁻¹ ^ (N + 2) * (4 : ℝ)⁻¹ ^ m := by
        have hs_tail : (∑' i : ℕ, if i ∈ ({0} : Finset ℕ) then 0 else g i) =
            ∑' i : ℕ, if i < N + 1 then (0 : ℝ) else (4 : ℝ)⁻¹ ^ (i + 1) := by
          refine tsum_congr fun i => ?_
          dsimp [g]
          by_cases hi0 : i = 0 <;> by_cases hiN : i ≤ N <;> simp [hi0, hiN] <;> omega
        rw [hs_tail]
        have hgeom : Summable fun i : ℕ => (4 : ℝ)⁻¹ ^ (i + 1) := by
          simpa [aSeq_sq_eq] using aSeq_sq_summable
        have hs_if : Summable fun i : ℕ => if i < N + 1 then (0 : ℝ) else (4 : ℝ)⁻¹ ^ (i + 1) :=
          Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact pow_nonneg h4nn _])
            (fun i => by split_ifs <;> [exact pow_nonneg h4nn _; exact le_rfl]) hgeom
        rw [← hs_if.sum_add_tsum_nat_add (N + 1)]
        have hfin0 : ∑ i ∈ Finset.range (N + 1),
            (if i < N + 1 then (0 : ℝ) else (4 : ℝ)⁻¹ ^ (i + 1)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_range] at hi; simp [hi]
        rw [hfin0, zero_add]
        refine tsum_congr fun m => ?_
        rw [if_neg (by omega), show m + (N + 1) + 1 = (N + 2) + m by omega, pow_add]
      have hgeom_sum : ∑' m : ℕ, (4 : ℝ)⁻¹ ^ (N + 2) * (4 : ℝ)⁻¹ ^ m =
          (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h4nn (by norm_num), pow_succ]
        ring
      rw [hsplit1, h0, hrest, hgeom_sum]
      ring
    linarith
  have hN_lt : (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1) < ε ^ 2 := by
    have hdist := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  nlinarith [norm_nonneg (repH2 (permH (cycPerm N)) v0Vec - w0Vec)]

/-! ### Unreachability: `∀ c U, c • piRep U v₀ ≠ w₀` -/

lemma dotProd_summable (x y : H) : Summable fun j : ℕ => starRingEnd ℂ (x j) * y j := by
  refine Summable.of_norm_bounded
    (((lp_summable_norm_sq x).add (lp_summable_norm_sq y)).mul_left (1 / 2 : ℝ)) ?_
  intro j
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖x j‖ - ‖y j‖)]

noncomputable def dotProd (x y : H) : ℂ := ∑' j : ℕ, starRingEnd ℂ (x j) * y j

lemma dotProd_self (x : H) : dotProd x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  dsimp [dotProd]
  calc ∑' j : ℕ, starRingEnd ℂ (x j) * x j
      = ∑' j : ℕ, ((‖x j‖ ^ 2 : ℝ) : ℂ) :=
        tsum_congr fun j => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((∑' j : ℕ, ‖x j‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    _ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [lp_norm_sq_eq_tsum x]

lemma dotProd_add_right (x y z : H) : dotProd x (y + z) = dotProd x y + dotProd x z := by
  dsimp [dotProd]
  calc ∑' j : ℕ, starRingEnd ℂ (x j) * (y + z) j
      = ∑' j : ℕ, (starRingEnd ℂ (x j) * y j + starRingEnd ℂ (x j) * z j) :=
        tsum_congr fun j => by rw [lp.coeFn_add, Pi.add_apply, mul_add]
    _ = (∑' j : ℕ, starRingEnd ℂ (x j) * y j) + ∑' j : ℕ, starRingEnd ℂ (x j) * z j :=
        (dotProd_summable x y).tsum_add (dotProd_summable x z)

lemma dotProd_add_left (x y z : H) : dotProd (x + y) z = dotProd x z + dotProd y z := by
  dsimp [dotProd]
  calc ∑' j : ℕ, starRingEnd ℂ ((x + y) j) * z j
      = ∑' j : ℕ, (starRingEnd ℂ (x j) * z j + starRingEnd ℂ (y j) * z j) :=
        tsum_congr fun j => by rw [lp.coeFn_add, Pi.add_apply, map_add, add_mul]
    _ = (∑' j : ℕ, starRingEnd ℂ (x j) * z j) + ∑' j : ℕ, starRingEnd ℂ (y j) * z j :=
        (dotProd_summable x z).tsum_add (dotProd_summable y z)

lemma dotProd_smul_right (x y : H) (c : ℂ) : dotProd x (c • y) = c * dotProd x y := by
  dsimp [dotProd]
  calc ∑' j : ℕ, starRingEnd ℂ (x j) * (c • y) j
      = ∑' j : ℕ, c * (starRingEnd ℂ (x j) * y j) :=
        tsum_congr fun j => by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    _ = c * ∑' j : ℕ, starRingEnd ℂ (x j) * y j := tsum_mul_left

lemma dotProd_smul_left (x y : H) (c : ℂ) :
    dotProd (c • x) y = starRingEnd ℂ c * dotProd x y := by
  dsimp [dotProd]
  calc ∑' j : ℕ, starRingEnd ℂ ((c • x) j) * y j
      = ∑' j : ℕ, starRingEnd ℂ c * (starRingEnd ℂ (x j) * y j) :=
        tsum_congr fun j => by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    _ = starRingEnd ℂ c * ∑' j : ℕ, starRingEnd ℂ (x j) * y j := tsum_mul_left

lemma dotProd_conj_symm (x y : H) : starRingEnd ℂ (dotProd x y) = dotProd y x := by
  dsimp [dotProd]
  have h1 := ((dotProd_summable x y).hasSum.map
    (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
  calc starRingEnd ℂ (∑' j : ℕ, starRingEnd ℂ (x j) * y j)
      = ∑' j : ℕ, starRingEnd ℂ (starRingEnd ℂ (x j) * y j) := h1.symm
    _ = ∑' j : ℕ, starRingEnd ℂ (y j) * x j := tsum_congr fun j => by simp [mul_comm]

lemma dotProd_norm_le (x y : H) : ‖dotProd x y‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp [dotProd]
  by_cases hy : y = 0
  · subst hy; simp [dotProd]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let s : ℝ := Real.sqrt (‖y‖ / ‖x‖)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hy0 hx0)
  have hs2 : s ^ 2 = ‖y‖ / ‖x‖ := Real.sq_sqrt (div_pos hy0 hx0).le
  have hsi2 : s⁻¹ ^ 2 = ‖x‖ / ‖y‖ := by rw [inv_pow, hs2, inv_div]
  have h_pt : ∀ j : ℕ, ‖starRingEnd ℂ (x j) * y j‖ ≤
      (1 / 2 : ℝ) * (s ^ 2 * ‖x j‖ ^ 2 + s⁻¹ ^ 2 * ‖y j‖ ^ 2) := by
    intro j
    rw [norm_mul, Complex.norm_conj]
    have hsq := sq_nonneg (s * ‖x j‖ - s⁻¹ * ‖y j‖)
    have h_mul : s * ‖x j‖ * (s⁻¹ * ‖y j‖) = ‖x j‖ * ‖y j‖ := by
      calc s * ‖x j‖ * (s⁻¹ * ‖y j‖) = (s * s⁻¹) * (‖x j‖ * ‖y j‖) := by ring
        _ = 1 * (‖x j‖ * ‖y j‖) := by rw [mul_inv_cancel₀ hs0.ne']
        _ = ‖x j‖ * ‖y j‖ := one_mul _
    nlinarith
  have hsx : Summable fun j : ℕ => s ^ 2 * ‖x j‖ ^ 2 :=
    (lp_summable_norm_sq x).mul_left (s ^ 2)
  have hsy : Summable fun j : ℕ => s⁻¹ ^ 2 * ‖y j‖ ^ 2 :=
    (lp_summable_norm_sq y).mul_left (s⁻¹ ^ 2)
  have hs_rhs : Summable fun j : ℕ =>
      (1 / 2 : ℝ) * (s ^ 2 * ‖x j‖ ^ 2 + s⁻¹ ^ 2 * ‖y j‖ ^ 2) :=
    (hsx.add hsy).mul_left (1 / 2 : ℝ)
  have h_norm : ‖dotProd x y‖ ≤ ∑' j : ℕ, ‖starRingEnd ℂ (x j) * y j‖ :=
    norm_tsum_le_tsum_norm (dotProd_summable x y).norm
  have h_le := Summable.tsum_le_tsum h_pt (dotProd_summable x y).norm hs_rhs
  have h_eval : ∑' j : ℕ, (1 / 2 : ℝ) * (s ^ 2 * ‖x j‖ ^ 2 + s⁻¹ ^ 2 * ‖y j‖ ^ 2) = ‖x‖ * ‖y‖ := by
    rw [tsum_mul_left, hsx.tsum_add hsy,
      tsum_mul_left, tsum_mul_left, ← lp_norm_sq_eq_tsum x, ← lp_norm_sq_eq_tsum y, hs2, hsi2]
    field_simp; ring
  linarith

noncomputable def dotProdCLM (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => dotProd x y
      map_add' := dotProd_add_right x
      map_smul' := fun c y => by simp [dotProd_smul_right] }
    ‖x‖ (dotProd_norm_le x)

lemma dotProd_re_eq (u v : H) :
    (dotProd u v).re = (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) := by
  have h1 : dotProd (u + v) (u + v) =
      dotProd u u + dotProd u v + dotProd v u + dotProd v v := by
    rw [dotProd_add_left, dotProd_add_right, dotProd_add_right]
    ring
  have h2 : dotProd (u - v) (u - v) =
      dotProd u u - dotProd u v - dotProd v u + dotProd v v := by
    have hsub1 : u - v = u + (-1 : ℂ) • v := by simp [sub_eq_add_neg]
    rw [hsub1, dotProd_add_left, dotProd_add_right, dotProd_add_right,
      dotProd_smul_left, dotProd_smul_right, dotProd_smul_left, dotProd_smul_right]
    simp; ring
  have h3 : dotProd (u + v) (u + v) - dotProd (u - v) (u - v) =
      2 * (dotProd u v + starRingEnd ℂ (dotProd u v)) := by
    rw [h1, h2, dotProd_conj_symm]
    ring
  rw [dotProd_self, dotProd_self] at h3
  have hre := congrArg Complex.re h3
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re, Complex.conj_re] at hre
  linarith

lemma dotProd_unitary (U : H ≃ₗᵢ[ℂ] H) (x y : H) : dotProd (U x) (U y) = dotProd x y := by
  apply Complex.ext
  · rw [dotProd_re_eq, dotProd_re_eq, ← U.map_add, ← U.map_sub, U.norm_map, U.norm_map]
  · have him : ∀ u v : H, (dotProd u v).im = -(dotProd u (Complex.I • v)).re := by
      intro u v
      rw [dotProd_smul_right]
      simp [Complex.I_re, Complex.I_im]
    rw [him (U x) (U y), him x y, dotProd_re_eq, dotProd_re_eq,
      ← U.map_smul, ← U.map_add, ← U.map_sub, U.norm_map, U.norm_map]

lemma dotProd_basisH (m k : ℕ) : dotProd (basisH m) (basisH k) = if k = m then 1 else 0 := by
  dsimp [dotProd]
  rw [tsum_eq_sum (s := {m}) fun j hj => by simp [basisH, Finset.mem_singleton.not.mp hj],
    Finset.sum_singleton]
  by_cases h : k = m
  · subst h; simp [basisH]
  · simp [basisH, h, Ne.symm h]

noncomputable def rowZero (A : H2) : H :=
  ⟨fun j => A (0, j), memℓp_of_summable_norm_sq
    ((lp_summable_norm_sq A).comp_injective fun _ _ h => (Prod.mk.inj h).2)⟩

@[simp] lemma rowZero_apply (A : H2) (j : ℕ) : rowZero A j = A (0, j) := rfl

lemma rowZero_norm_le (A : H2) : ‖rowZero A‖ ≤ ‖A‖ := by
  have hsq : ‖rowZero A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    let f : ℕ → ℕ × ℕ := fun j => (0, j)
    have hf_inj : Function.Injective f := fun _ _ h => (Prod.mk.inj h).2
    let g : ℕ × ℕ → ℝ := fun p => if p.1 = 0 then ‖A p‖ ^ 2 else 0
    have hs : Summable g := Summable.of_nonneg_of_le
      (fun p => by dsimp [g]; split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      (fun p => by dsimp [g]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (lp_summable_norm_sq A)
    have h0 : ∑' j : ℕ, ‖rowZero A j‖ ^ 2 = ∑' j : ℕ, ‖A (0, j)‖ ^ 2 := rfl
    have h1 : ∑' j : ℕ, ‖A (0, j)‖ ^ 2 = ∑' p : ℕ × ℕ, g p := by
      rw [← hf_inj.tsum_eq]
      · refine tsum_congr fun j => ?_; simp [g, f]
      · rintro ⟨a, b⟩ hp
        by_cases ha : a = 0
        · subst ha; exact ⟨b, rfl⟩
        · exfalso; apply hp; simp [g, ha]
    rw [h0, h1]
    exact Summable.tsum_le_tsum (fun p => by dsimp [g]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      hs (lp_summable_norm_sq A)
  nlinarith [norm_nonneg (rowZero A), norm_nonneg A]

noncomputable def rowZeroCLM : H2 →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := rowZero
      map_add' := fun A B => lp.ext (funext fun _ => rfl)
      map_smul' := fun c A => lp.ext (funext fun _ => rfl) }
    1 (fun A => by simpa using rowZero_norm_le A)

lemma hasSum_v0 : HasSum (fun k : ℕ => (aSeq k : ℂ) • basisH2 k k) v0Vec := by
  change Tendsto (fun T : Finset ℕ => ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) atTop (𝓝 v0Vec)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := summable_finset_tail_lt (fun k => sq_nonneg (aSeq k)) aSeq_sq_summable
    (sq_pos_of_pos hε)
  refine ⟨S, fun T hT => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hnorm_sq : ‖v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    obtain ⟨_, _, _, hsplit⟩ := summable_split_of_prod
      (lp_summable_norm_sq (v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k))
    have hup0_pt : ∀ q : StrictPair,
        ‖(v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) q.1‖ ^ 2 = 0 := by
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖v0Vec (i, j) - (∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (i, j)‖ ^ 2 = 0
      have hv : v0Vec (i, j) = 0 := by dsimp [v0Vec]; rw [if_neg hij.ne]
      have hs : (∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (i, j) = 0 := by
        simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          basisH2_apply, Prod.mk.injEq]
        exact Finset.sum_eq_zero fun k _ => by
          rw [if_neg (fun h => hij.ne (h.1.trans h.2.symm)), mul_zero]
      rw [hv, hs, sub_zero, norm_zero, zero_pow two_ne_zero]
    have hup0 : (∑' q : StrictPair,
        ‖(v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) q.1‖ ^ 2) = 0 := by
      rw [tsum_eq_sum (s := ∅) fun q _ => hup0_pt q]; simp
    have hlo0_pt : ∀ q : StrictPair,
        ‖(v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (q.1.2, q.1.1)‖ ^ 2 = 0 := by
      rintro ⟨⟨i, j⟩, hij⟩
      change ‖v0Vec (j, i) - (∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (j, i)‖ ^ 2 = 0
      have hv : v0Vec (j, i) = 0 := by dsimp [v0Vec]; rw [if_neg hij.ne']
      have hs : (∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (j, i) = 0 := by
        simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          basisH2_apply, Prod.mk.injEq]
        exact Finset.sum_eq_zero fun k _ => by
          rw [if_neg (fun h => hij.ne' (h.1.trans h.2.symm)), mul_zero]
      rw [hv, hs, sub_zero, norm_zero, zero_pow two_ne_zero]
    have hlo0 : (∑' q : StrictPair,
        ‖(v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (q.1.2, q.1.1)‖ ^ 2) = 0 := by
      rw [tsum_eq_sum (s := ∅) fun q _ => hlo0_pt q]; simp
    rw [hsplit, hup0, hlo0, add_zero, add_zero]
    have heq_diag : (fun i : ℕ => ‖(v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k) (i, i)‖ ^ 2) =
        fun i => if i ∈ T then 0 else (aSeq i) ^ 2 := by
      ext i
      simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v0Vec, basisH2_apply, Prod.mk.injEq, ↓reduceIte]
      by_cases hi : i ∈ T
      · rw [Finset.sum_eq_single i (fun k _ hki => by
              rw [if_neg (fun (h : i = k ∧ i = k) => hki h.1.symm), mul_zero])
            (fun h => absurd hi h),
          if_pos ⟨rfl, rfl⟩, mul_one, sub_self, norm_zero, zero_pow two_ne_zero, if_pos hi]
      · rw [Finset.sum_eq_zero fun k hk => by
              rw [if_neg (fun (h : i = k ∧ i = k) => hi (h.1 ▸ hk)), mul_zero],
          sub_zero, if_neg hi, Complex.norm_real, Real.norm_of_nonneg (aSeq_pos i).le]
    rw [heq_diag]
    exact hS T hT
  nlinarith [norm_nonneg (v0Vec - ∑ k ∈ T, (aSeq k : ℂ) • basisH2 k k)]

lemma not_in_projective_orbit (c : ℂ) (U : H ≃ₗᵢ[ℂ] H) :
    c • piRep U (symSubEquivH v0Sym) ≠ symSubEquivH w0Sym := by
  intro heq
  have h1 : symSubEquivH (c • repSym U v0Sym) = symSubEquivH w0Sym := by
    have := heq
    dsimp [piRep] at this
    simpa [map_smul] using this
  have h2 : c • repSym U v0Sym = w0Sym := symSubEquivH.injective h1
  have h3 : c • repH2 U v0Vec = w0Vec := congrArg Subtype.val h2
  have h_row_w0 : rowZeroCLM w0Vec = 0 := by
    apply lp.ext; funext j; dsimp [rowZeroCLM, rowZero, w0Vec]; simp
  have h_row_sum : HasSum
      (fun k : ℕ => ((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k))
      (rowZeroCLM (repH2 U v0Vec)) := by
    have hrep := (repH2 U).toLinearIsometry.toContinuousLinearMap.hasSum hasSum_v0
    have hmap := rowZeroCLM.hasSum hrep
    have hterm : ∀ k : ℕ,
        rowZeroCLM ((repH2 U).toLinearIsometry.toContinuousLinearMap ((aSeq k : ℂ) • basisH2 k k)) =
          ((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k) := by
      intro k
      apply lp.ext; funext j
      change rowZero (repH2 U ((aSeq k : ℂ) • basisH2 k k)) j =
        ((aSeq k : ℂ) * (U (basisH k)) 0) * (U (basisH k)) j
      rw [rowZero_apply, (repH2 U).map_smul]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, repH2_basisH2]
      ring
    have hmap_eq : (fun k : ℕ =>
          rowZeroCLM ((repH2 U).toLinearIsometry.toContinuousLinearMap ((aSeq k : ℂ) • basisH2 k k))) =
        fun k : ℕ => ((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k) :=
      funext hterm
    rwa [hmap_eq] at hmap
  have h_dot_zero : ∀ m : ℕ, (c * (aSeq m : ℂ)) * (U (basisH m)) 0 = 0 := by
    intro m
    let L : H →L[ℂ] ℂ := dotProdCLM (U (basisH m))
    have hL := L.hasSum h_row_sum
    have h_tsum : ∑' k : ℕ, L (((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k)) =
        L (rowZeroCLM (repH2 U v0Vec)) := hL.tsum_eq
    have h_lhs : ∑' k : ℕ, L (((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k)) =
        (aSeq m : ℂ) * (U (basisH m)) 0 := by
      have hterm : ∀ k : ℕ, L (((aSeq k : ℂ) * (U (basisH k)) 0) • U (basisH k)) =
          if k = m then (aSeq m : ℂ) * (U (basisH m)) 0 else 0 := by
        intro k
        dsimp [L, dotProdCLM]
        rw [dotProd_smul_right, dotProd_unitary, dotProd_basisH]
        split_ifs with hk
        · subst hk; ring
        · ring
      simp_rw [hterm]
      rw [tsum_ite_eq m]
    have hc_rhs : c * L (rowZeroCLM (repH2 U v0Vec)) = 0 := by
      have : L (rowZeroCLM (c • repH2 U v0Vec)) = L (rowZeroCLM w0Vec) := by rw [h3]
      rw [map_smul, map_smul, smul_eq_mul, h_row_w0, map_zero] at this
      exact this
    rw [h_lhs] at h_tsum
    rw [← h_tsum] at hc_rhs
    calc (c * (aSeq m : ℂ)) * (U (basisH m)) 0
        = c * ((aSeq m : ℂ) * (U (basisH m)) 0) := by ring
      _ = 0 := hc_rhs
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h2
    exact w0Sym_ne_zero h2.symm
  have hUm0 : ∀ m : ℕ, (U (basisH m)) 0 = 0 := by
    intro m
    have hm := h_dot_zero m
    have ha : (aSeq m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (aSeq_pos m).ne'
    have hca : c * (aSeq m : ℂ) ≠ 0 := mul_ne_zero hc0 ha
    exact (mul_eq_zero.mp hm).resolve_left hca
  have h_inv_zero : ∀ m : ℕ, (U.symm (basisH 0)) m = 0 := by
    intro m
    have h1 : dotProd (basisH m) (U.symm (basisH 0)) = (U.symm (basisH 0)) m := by
      dsimp [dotProd]
      rw [tsum_eq_sum (s := {m}) fun j hj => by
        simp [basisH, Finset.mem_singleton.not.mp hj], Finset.sum_singleton]
      simp [basisH]
    have h2 : dotProd (U (basisH m)) (basisH 0) = starRingEnd ℂ ((U (basisH m)) 0) := by
      dsimp [dotProd]
      rw [tsum_eq_sum (s := {0}) fun j hj => by
        simp [basisH, Finset.mem_singleton.not.mp hj], Finset.sum_singleton]
      simp [basisH]
    have h_iso := dotProd_unitary U (basisH m) (U.symm (basisH 0))
    rw [U.apply_symm_apply, h1, h2, hUm0 m, map_zero] at h_iso
    exact h_iso.symm
  have h_zero_vec : U.symm (basisH 0) = 0 := lp.ext (funext h_inv_zero)
  have h_norm := U.symm.norm_map (basisH 0)
  rw [h_zero_vec, norm_zero, basisH_norm 0] at h_norm
  norm_num at h_norm

end OMA.P_mo_127956

open OMA.P_mo_127956 OMA.S_mo_127956

theorem OMA.solution : type_of% @OMA.S_mo_127956.main := by
  refine ⟨piRep, piRep_refl, piRep_trans, piRep_strongly_continuous, repSym_irreducible,
    symSubEquivH v0Sym, symSubEquivH w0Sym, ?_, ?_, ?_, ?_⟩
  · intro h
    exact v0Sym_ne_zero (symSubEquivH.injective (by simpa using h))
  · intro h
    exact w0Sym_ne_zero (symSubEquivH.injective (by simpa using h))
  · intro ε hε
    obtain ⟨N, hN⟩ := repH2_cycPerm_approx hε
    refine ⟨permH (cycPerm N), ?_⟩
    have hnorm : ‖piRep (permH (cycPerm N)) (symSubEquivH v0Sym) - symSubEquivH w0Sym‖ =
        ‖repH2 (permH (cycPerm N)) v0Vec - w0Vec‖ := by
      have heq : piRep (permH (cycPerm N)) (symSubEquivH v0Sym) - symSubEquivH w0Sym =
          symSubEquivH (repSym (permH (cycPerm N)) v0Sym - w0Sym) := by
        dsimp [piRep]
        simp [map_sub]
      rw [heq, symSubEquivH.norm_map]
      rfl
    rw [hnorm]
    exact hN
  · intro c U
    exact not_in_projective_orbit c U
