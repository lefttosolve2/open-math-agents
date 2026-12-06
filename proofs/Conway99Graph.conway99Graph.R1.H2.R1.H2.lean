import OMAReductions.R_Conway99Graph_conway99Graph_R1_H2_R1

/-!
Copyright 2026 AlexZander-666. Released under the Apache-2.0 license.

Uniform completion for positive degree deficiency at most six.
The indicator-counting bridge follows the merged Conway99Graph R1 reduction
by Cryptokraken974, also under Apache-2.0. The local target is the merged
reduction by galkatz373. No unmerged submission is used.
-/

/-! Integer data for a graph packing with total degree deficiency at most six. -/

namespace ConwayRepair

abbrev V := Fin 99

structure Data where
  a : V → V → ℤ
  d : V → ℕ
  e : V → V → ℤ
  a_cases : ∀ x y, a x y = 0 ∨ a x y = 1
  a_symm : ∀ x y, a x y = a y x
  a_diag : ∀ x, a x x = 0
  d_le : ∀ x, d x ≤ 14
  total : ∑ x, d x ≤ 6
  a_row : ∀ x, ∑ y, a x y = 14 - (d x : ℤ)
  e_nonneg : ∀ x y, 0 ≤ e x y
  e_symm : ∀ x y, e x y = e y x
  e_diag : ∀ x, e x x = (d x : ℤ)
  off : ∀ x y, x ≠ y → e x y + a x y + ∑ z, a x z * a z y = 2
  e_row : ∀ x, ∑ y, e x y = 15 * (d x : ℤ) + ∑ y, a x y * (d y : ℤ)
  comm : ∀ x y, (∑ z, a x z * e z y) - (∑ z, e x z * a z y) =
    2 * ((d y : ℤ) - (d x : ℤ))

namespace Data

variable (P : Data)

theorem a_nonneg (x y : V) : 0 ≤ P.a x y := by
  rcases P.a_cases x y with h | h <;> omega

theorem a_le_one (x y : V) : P.a x y ≤ 1 := by
  rcases P.a_cases x y with h | h <;> omega

abbrev Private (p s : V) : Prop :=
  P.d p = 0 ∧ P.a p s = 1 ∧ ∀ t, t ≠ s → P.a p t * (P.d t : ℤ) = 0

abbrev RegularZero : Prop :=
  ∀ x y, P.d x = 0 → P.d y = 0 → P.e x y = 0

end Data
end ConwayRepair

/-! Private regular neighbors and saturation among regular vertices. -/

namespace ConwayRepair.Data

variable (P : ConwayRepair.Data)

private theorem sum_defect_int : (∑ x, (P.d x : ℤ)) ≤ 6 := by
  exact_mod_cast P.total

private theorem zero_of_sum_zero (f : V → ℤ) (hf : ∀ x, 0 ≤ f x)
    (h : (∑ x, f x) = 0) (x : V) : f x = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hf y)).mp h x (Finset.mem_univ x)

private theorem pair_budget (s t : V) (hst : s ≠ t) :
    P.a s t + (∑ y, P.a s y * P.a y t) ≤ 2 := by
  linarith [P.off s t hst, P.e_nonneg s t]

set_option maxHeartbeats 800000 in
theorem private_exists (s : V) : ∃ p, P.Private p s := by
  classical
  let S : Finset V := Finset.univ.erase s
  let w : V → ℤ := fun y => (P.d y : ℤ) + ∑ t ∈ S, P.a y t * (P.d t : ℤ)
  have hw : ∀ y, 0 ≤ w y := by
    intro y
    apply add_nonneg (Int.natCast_nonneg _)
    exact Finset.sum_nonneg fun t _ => mul_nonneg (P.a_nonneg y t) (Int.natCast_nonneg _)
  have hfirst : (∑ t, P.a s t * (P.d t : ℤ)) = ∑ t ∈ S, P.a s t * (P.d t : ℤ) := by
    symm
    apply Finset.sum_subset (Finset.erase_subset s Finset.univ)
    intro t _ ht
    have hts : t = s := by simpa [S] using ht
    subst t
    simp [P.a_diag]
  have hidentity : (∑ y, P.a s y * w y) =
      ∑ t ∈ S, (P.a s t + ∑ y, P.a s y * P.a y t) * (P.d t : ℤ) := by
    calc
      _ = (∑ y, P.a s y * (P.d y : ℤ)) +
          ∑ y, ∑ t ∈ S, P.a s y * (P.a y t * (P.d t : ℤ)) := by
        simp only [w, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ = (∑ t ∈ S, P.a s t * (P.d t : ℤ)) +
          ∑ t ∈ S, ∑ y, P.a s y * (P.a y t * (P.d t : ℤ)) := by
        rw [hfirst, Finset.sum_comm]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        ring
  have hweight : (∑ y, P.a s y * w y) ≤ 2 * ∑ t ∈ S, (P.d t : ℤ) := by
    rw [hidentity, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_right
    · apply pair_budget P s t
      exact (Finset.mem_erase.mp ht).1.symm
    · exact Int.natCast_nonneg _
  have htotal : (∑ t ∈ S, (P.d t : ℤ)) + (P.d s : ℤ) ≤ 6 := by
    have hid : (∑ t ∈ S, (P.d t : ℤ)) + (P.d s : ℤ) = ∑ t, (P.d t : ℤ) := by
      exact Finset.sum_erase_add _ _ (Finset.mem_univ s)
    rw [hid]
    exact sum_defect_int P
  have hex : ∃ p, P.a s p = 1 ∧ w p = 0 := by
    by_contra hnot
    have h : ∀ p, P.a s p = 1 → w p ≠ 0 := fun p hp hw => hnot ⟨p, hp, hw⟩
    have hsum : (∑ y, P.a s y) ≤ ∑ y, P.a s y * w y := by
      apply Finset.sum_le_sum
      intro y _
      rcases P.a_cases s y with ha | ha
      · simp [ha]
      · have hpos : 1 ≤ w y := by have := h y ha; have := hw y; omega
        simpa [ha] using hpos
    rw [P.a_row] at hsum
    have hd : 0 ≤ (P.d s : ℤ) := Int.natCast_nonneg _
    linarith
  obtain ⟨p, hap, hwp⟩ := hex
  have hp : P.d p = 0 := by
    have hsum : 0 ≤ ∑ t ∈ S, P.a p t * (P.d t : ℤ) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (P.a_nonneg p t) (Int.natCast_nonneg _)
    have hdp : 0 ≤ (P.d p : ℤ) := Int.natCast_nonneg _
    dsimp [w] at hwp
    have : (P.d p : ℤ) = 0 := by linarith
    exact_mod_cast this
  refine ⟨p, hp, ?_, ?_⟩
  · rw [P.a_symm]
    exact hap
  · intro t hts
    have hs : (∑ t ∈ S, P.a p t * (P.d t : ℤ)) = 0 := by simpa [w, hp] using hwp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (P.a_nonneg p u) (Int.natCast_nonneg _))).mp
        hs t (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)

set_option maxHeartbeats 400000 in
theorem regular_zero : P.RegularZero := by
  intro x y hx hy
  obtain ⟨p, hp, hpx, hother⟩ := private_exists P x
  have hpweight : (∑ t, P.a p t * (P.d t : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    by_cases htx : t = x
    · subst t
      simp [hx]
    · exact hother t htx
  have hprow : (∑ t, P.e p t) = 0 := by
    rw [P.e_row, hpweight, hp]
    norm_num
  have hpzero : ∀ t, P.e p t = 0 := fun t =>
    zero_of_sum_zero (fun t => P.e p t) (P.e_nonneg p) hprow t
  have hright : (∑ t, P.e p t * P.a t y) = 0 := by
    simp [hpzero]
  have hleft : (∑ t, P.a p t * P.e t y) = 0 := by
    have hc := P.comm p y
    rw [hright, hp, hy] at hc
    linarith
  have hterm : P.a p x * P.e x y = 0 :=
    zero_of_sum_zero (fun t => P.a p t * P.e t y)
      (fun t => mul_nonneg (P.a_nonneg p t) (P.e_nonneg t y)) hleft x
  simpa [hpx] using hterm

end ConwayRepair.Data

/-! Algebraic completion of a packing from regular and private vertices. -/

namespace ConwayRepair.Data

variable (P : Data)

theorem private_sum {s p : V} (hp : P.Private p s) (_hs : 0 < P.d s)
    (f : V → ℤ) (hf : ∀ t, P.d t = 0 → f t = 0) :
    ∑ t, P.a p t * f t = f s := by
  classical
  have hsum : (∑ t, P.a p t * f t) = P.a p s * f s := by
    apply Finset.sum_eq_single s
    · intro t _ hts
      by_cases ht : P.d t = 0
      · rw [hf t ht, mul_zero]
      · have hm := hp.2.2 t hts
        have hdt : (P.d t : ℤ) ≠ 0 := by exact_mod_cast ht
        rw [(mul_eq_zero.mp hm).resolve_right hdt, zero_mul]
    · simp
  rw [hsum, hp.2.1, one_mul]

def repair (p : V → V) (x y : V) : ℤ :=
  if 0 < P.d x then P.e (p x) y else 0

theorem repair_nonneg (p : V → V) (x y : V) : 0 ≤ P.repair p x y := by
  unfold repair
  split
  · exact P.e_nonneg _ _
  · exact le_rfl

theorem repair_regular_row (p : V → V) {x : V} (hx : P.d x = 0) (y : V) :
    P.repair p x y = 0 := by simp [repair, hx]

theorem repair_symm (hrr : P.RegularZero) (p : V → V)
    (hp : ∀ s, 0 < P.d s → P.Private (p s) s) (x y : V) :
    P.repair p x y = P.repair p y x := by
  classical
  by_cases hx : 0 < P.d x
  · by_cases hy : 0 < P.d y
    · have hcomm := P.comm (p x) (p y)
      have hl : (∑ z, P.a (p x) z * P.e z (p y)) = P.e x (p y) := by
        apply P.private_sum (hp x hx) hx
        intro z hz
        exact hrr z (p y) hz (hp y hy).1
      have hr : (∑ z, P.e (p x) z * P.a z (p y)) = P.e (p x) y := by
        calc
          _ = ∑ z, P.a (p y) z * P.e (p x) z := by
            apply Finset.sum_congr rfl
            intro z _
            rw [P.a_symm z (p y), mul_comm]
          _ = P.e (p x) y := by
            apply P.private_sum (hp y hy) hy
            intro z hz
            exact hrr (p x) z (hp x hx).1 hz
      rw [hl, hr, (hp x hx).1, (hp y hy).1] at hcomm
      simp only [repair, hx, hy, if_true]
      rw [P.e_symm (p y) x]
      omega
    · have hy0 : P.d y = 0 := by omega
      simp [repair, hx, hy, hrr (p x) y (hp x hx).1 hy0]
  · have hx0 : P.d x = 0 := by omega
    by_cases hy : 0 < P.d y
    · simp [repair, hx, hy, hrr (p y) x (hp y hy).1 hx0]
    · simp [repair, hx, hy]

theorem repair_row (p : V → V)
    (hp : ∀ s, 0 < P.d s → P.Private (p s) s) (x : V) :
    ∑ y, P.repair p x y = (P.d x : ℤ) := by
  classical
  by_cases hx : 0 < P.d x
  · simp only [repair, hx, if_true]
    rw [P.e_row, (hp x hx).1]
    have hsum := P.private_sum (hp x hx) hx (fun y => (P.d y : ℤ)) (by simp)
    simpa using hsum
  · have hx0 : P.d x = 0 := by omega
    simp [repair, hx0]

theorem slack_regular (hrr : P.RegularZero) (p : V → V)
    (hp : ∀ s, 0 < P.d s → P.Private (p s) s)
    {x : V} (hx : P.d x = 0) (y : V) :
    P.e x y = ∑ z, P.a x z * P.repair p z y := by
  classical
  by_cases hy : 0 < P.d y
  · have hcomm := P.comm (p y) x
    have hl : (∑ z, P.a (p y) z * P.e z x) = P.e y x := by
      apply P.private_sum (hp y hy) hy
      intro z hz
      exact hrr z x hz hx
    rw [hl, (hp y hy).1, hx] at hcomm
    have hrow : (∑ z, P.e (p y) z * P.a z x) =
        ∑ z, P.a x z * P.repair p z y := by
      apply Finset.sum_congr rfl
      intro z _
      rw [P.repair_symm hrr p hp z y]
      simp only [repair, hy, if_true]
      rw [P.a_symm z x, mul_comm]
    rw [hrow, P.e_symm y x] at hcomm
    omega
  · have hy0 : P.d y = 0 := by omega
    rw [hrr x y hx hy0]
    symm
    apply Finset.sum_eq_zero
    intro z _
    rw [P.repair_symm hrr p hp z y, P.repair_regular_row p hy0, mul_zero]

def mprod (f g : V → V → ℤ) (x y : V) : ℤ :=
  ∑ z, f x z * g z y

theorem mprod_assoc (f g h : V → V → ℤ) (x y : V) :
    mprod (mprod f g) h x y = mprod f (mprod g h) x y := by
  classical
  unfold mprod
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem mprod_zero_row (f g : V → V → ℤ) {x : V}
    (hx : ∀ z, f x z = 0) (y : V) : mprod f g x y = 0 := by
  simp [mprod, hx]

theorem slack_base (x y : V) :
    P.e x y + P.a x y + mprod P.a P.a x y = 2 + if x = y then 12 else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    have hsum : mprod P.a P.a x x = ∑ z, P.a x z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [P.a_symm z x]
      rcases P.a_cases x z with h | h <;> rw [h] <;> norm_num
    rw [hsum, P.e_diag, P.a_diag, P.a_row]
    simp
  · simpa [mprod, hxy] using P.off x y hxy

theorem repair_identity (hrr : P.RegularZero) (p : V → V)
    (hp : ∀ s, 0 < P.d s → P.Private (p s) s) (x y : V) :
    P.e x y = mprod P.a (P.repair p) x y + mprod (P.repair p) P.a x y +
      mprod (P.repair p) (P.repair p) x y + P.repair p x y := by
  classical
  let b := P.repair p
  have hbreg : ∀ z, P.d z = 0 → ∀ w, b z w = 0 := by
    intro z hz w
    exact P.repair_regular_row p hz w
  have hcol : ∑ z, b z y = (P.d y : ℤ) := by
    calc
      _ = ∑ z, b y z := by
        apply Finset.sum_congr rfl
        intro z _
        exact P.repair_symm hrr p hp z y
      _ = _ := P.repair_row p hp y
  by_cases hx : 0 < P.d x
  · have hpx := hp x hx
    have hselection (f : V → V → ℤ) (hf : ∀ z, P.d z = 0 → ∀ w, f z w = 0) :
        mprod P.a f (p x) y = f x y := by
      exact P.private_sum hpx hx (fun z => f z y) (fun z hz => hf z hz y)
    have hbbreg : ∀ z, P.d z = 0 → ∀ w, mprod b b z w = 0 := by
      intro z hz w
      exact mprod_zero_row _ _ (hbreg z hz) w
    have hbareg : ∀ z, P.d z = 0 → ∀ w, mprod b P.a z w = 0 := by
      intro z hz w
      exact mprod_zero_row _ _ (hbreg z hz) w
    have heab : ∀ z, P.e (p x) z = mprod P.a b (p x) z := by
      intro z
      exact P.slack_regular hrr p hp hpx.1 z
    have heprod : mprod P.e b (p x) y = mprod b b x y := by
      calc
        _ = mprod (mprod P.a b) b (p x) y := by simp only [mprod, heab]
        _ = mprod P.a (mprod b b) (p x) y := mprod_assoc _ _ _ _ _
        _ = _ := hselection _ hbbreg
    have heaprod : mprod P.e P.a (p x) y = mprod b P.a x y := by
      calc
        _ = mprod (mprod P.a b) P.a (p x) y := by simp only [mprod, heab]
        _ = mprod P.a (mprod b P.a) (p x) y := mprod_assoc _ _ _ _ _
        _ = _ := hselection _ hbareg
    have hbase : mprod (mprod P.a P.a) b (p x) y + mprod P.a b (p x) y +
        mprod P.e b (p x) y = 2 * (P.d y : ℤ) := by
      have heq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
        (fun z (_ : z ∈ Finset.univ) => congrArg (fun t : ℤ => t * b z y) (P.slack_base (p x) z))
      have hdelta : (∑ z, (if p x = z then (12 : ℤ) else 0) * b z y) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : p x = z
        · subst z
          rw [hbreg (p x) hpx.1]
          simp
        · simp [hz]
      simp_rw [add_mul, Finset.sum_add_distrib] at heq
      rw [hdelta, ← Finset.mul_sum, hcol] at heq
      change mprod P.e b (p x) y + mprod P.a b (p x) y +
        mprod (mprod P.a P.a) b (p x) y = 2 * (P.d y : ℤ) + 0 at heq
      linarith
    rw [heprod, hselection _ hbreg, mprod_assoc] at hbase
    have hcomm := P.comm (p x) y
    change mprod P.a P.e (p x) y - mprod P.e P.a (p x) y = _ at hcomm
    rw [heaprod, hpx.1] at hcomm
    norm_num only [Nat.cast_zero, sub_zero] at hcomm
    have hdiff : mprod P.a P.e (p x) y - mprod P.a (mprod P.a b) (p x) y =
        P.e x y - mprod P.a b x y := by
      calc
        _ = ∑ z, P.a (p x) z * (P.e z y - mprod P.a b z y) := by
          simp only [mprod, mul_sub, Finset.sum_sub_distrib]
        _ = _ := P.private_sum hpx hx _ (by
          intro z hz
          rw [P.slack_regular hrr p hp hz y]
          simp [mprod, b])
    change P.e x y = mprod P.a b x y + mprod b P.a x y + mprod b b x y + b x y
    linarith only [hbase, hcomm, hdiff]
  · have hx0 : P.d x = 0 := by omega
    change P.e x y = mprod P.a b x y + mprod b P.a x y + mprod b b x y + b x y
    rw [mprod_zero_row _ _ (hbreg x hx0), mprod_zero_row _ _ (hbreg x hx0), hbreg x hx0]
    simpa only [add_zero, mprod, b] using P.slack_regular hrr p hp hx0 y

theorem repair_properties (hrr : P.RegularZero) (p : V → V)
    (hp : ∀ s, 0 < P.d s → P.Private (p s) s) :
    (∀ x, P.repair p x x = 0) ∧
      ∀ x y, P.repair p x y ≤ 1 ∧ P.a x y * P.repair p x y = 0 := by
  classical
  let b := P.repair p
  have hbsym (x y : V) : b x y = b y x := P.repair_symm hrr p hp x y
  have hbnonneg (x y : V) : 0 ≤ b x y := P.repair_nonneg p x y
  have hsq (x y : V) : b x y ≤ b x y * b x y := by
    have hn := hbnonneg x y
    have hcases : b x y = 0 ∨ 1 ≤ b x y := by omega
    rcases hcases with h | h
    · rw [h]; norm_num
    · nlinarith
  have hdiag (x : V) : b x x = 0 ∧
      (∑ y, b x y * b x y) = ∑ y, b x y ∧ (∑ y, P.a x y * b x y) = 0 := by
    have hi := P.repair_identity hrr p hp x x
    have hab : mprod P.a b x x = ∑ z, P.a x z * b x z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hbsym z x]
    have hba : mprod b P.a x x = ∑ z, P.a x z * b x z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [P.a_symm z x, mul_comm]
    have hbb : mprod b b x x = ∑ z, b x z * b x z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hbsym z x]
    change P.e x x = mprod P.a b x x + mprod b P.a x x + mprod b b x x + b x x at hi
    rw [hab, hba, hbb, P.e_diag, ← P.repair_row p hp x] at hi
    have hs : (∑ z, b x z) ≤ ∑ z, b x z * b x z :=
      Finset.sum_le_sum fun z _ => hsq x z
    have hprod : 0 ≤ ∑ z, P.a x z * b x z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (P.a_nonneg x z) (P.repair_nonneg p x z)
    have hn := hbnonneg x x
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨fun x => (hdiag x).1, ?_⟩
  intro x y
  have hgap : (∑ z, (b x z * b x z - b x z)) = 0 := by
    rw [Finset.sum_sub_distrib, (hdiag x).2.1]
    ring
  have hterm : b x y * b x y - b x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sub_nonneg.mpr (hsq x z))).mp
      hgap y (Finset.mem_univ y)
  have hprod : P.a x y * b x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (P.a_nonneg x z) (P.repair_nonneg p x z))).mp
      (hdiag x).2.2 y (Finset.mem_univ y)
  exact ⟨by change b x y ≤ 1; nlinarith, hprod⟩

theorem admissible (hrr : P.RegularZero)
    (hpriv : ∀ s, 0 < P.d s → ∃ p, P.Private p s) (hpos : 0 < ∑ x, P.d x) :
    ∃ u v, u ≠ v ∧ P.a u v = 0 ∧ 1 ≤ P.e u v ∧
      (∀ z, P.a u z = 1 → 1 ≤ P.e v z) ∧
      (∀ z, P.a v z = 1 → 1 ≤ P.e u z) := by
  classical
  have hpall : ∀ s, ∃ p, 0 < P.d s → P.Private p s := by
    intro s
    by_cases hs : 0 < P.d s
    · obtain ⟨p, hp⟩ := hpriv s hs
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => False.elim (hs h)⟩
  choose p hp using hpall
  let b := P.repair p
  have hprop := P.repair_properties hrr p hp
  change (∀ x, b x x = 0) ∧ ∀ x y, b x y ≤ 1 ∧ P.a x y * b x y = 0 at hprop
  have hbsym (x y : V) : b x y = b y x := P.repair_symm hrr p hp x y
  obtain ⟨u, hu⟩ : ∃ u, 0 < P.d u := by
    by_contra! h
    have hz : ∑ x, P.d x = 0 := Finset.sum_eq_zero (fun x _ => by have := h x; omega)
    omega
  obtain ⟨v, hv⟩ : ∃ v, 0 < b u v := by
    by_contra! h
    have hle : (∑ v, b u v) ≤ 0 := Finset.sum_nonpos (fun v _ => h v)
    rw [P.repair_row p hp u] at hle
    have hcast : 0 < (P.d u : ℤ) := by exact_mod_cast hu
    linarith
  have huv : b u v = 1 := by have := (hprop.2 u v).1; omega
  have hvu : b v u = 1 := by rw [hbsym v u]; exact huv
  have hne : u ≠ v := by
    intro h
    subst v
    have := hprop.1 u
    omega
  have ha : P.a u v = 0 := by
    have hz := (hprop.2 u v).2
    change P.a u v * b u v = 0 at hz
    simpa [huv] using hz
  have hab_nonneg (x y : V) : 0 ≤ mprod P.a b x y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (P.a_nonneg x z) (P.repair_nonneg p z y)
  have hba_nonneg (x y : V) : 0 ≤ mprod b P.a x y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (P.repair_nonneg p x z) (P.a_nonneg z y)
  have hbb_nonneg (x y : V) : 0 ≤ mprod b b x y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (P.repair_nonneg p x z) (P.repair_nonneg p z y)
  have hid (x y : V) := P.repair_identity hrr p hp x y
  have huv_e : 1 ≤ P.e u v := by
    have hi := hid u v
    change P.e u v = mprod P.a b u v + mprod b P.a u v + mprod b b u v + b u v at hi
    rw [huv] at hi
    linarith [hab_nonneg u v, hba_nonneg u v, hbb_nonneg u v]
  have hlocal (x y z : V) (hb : b x y = 1) (haz : P.a y z = 1) : 1 ≤ P.e x z := by
    have hterm : b x y * P.a y z ≤ mprod b P.a x z :=
      Finset.single_le_sum (fun w _ => mul_nonneg (P.repair_nonneg p x w) (P.a_nonneg w z))
        (Finset.mem_univ y)
    rw [hb, haz] at hterm
    have hi := hid x z
    change P.e x z = mprod P.a b x z + mprod b P.a x z + mprod b b x z + b x z at hi
    linarith [hab_nonneg x z, hbb_nonneg x z, P.repair_nonneg p x z]
  exact ⟨u, v, hne, ha, huv_e, fun z hz => hlocal v u z hvu hz,
    fun z hz => hlocal u v z huv hz⟩

end ConwayRepair.Data

/-! Conversion of common-neighbor packing inequalities to integer matrix data.
The indicator-counting argument follows the merged reduction by Cryptokraken974,
licensed under Apache-2.0. -/

namespace ConwayRepair

open scoped Classical

noncomputable def graphA (G : SimpleGraph V) (x y : V) : ℤ :=
  if G.Adj x y then 1 else 0

noncomputable def graphD (G : SimpleGraph V) (x : V) : ℕ :=
  14 - G.degree x

noncomputable def graphC (G : SimpleGraph V) (x y : V) : ℤ :=
  ∑ z, graphA G x z * graphA G z y

noncomputable def graphE (G : SimpleGraph V) (x y : V) : ℤ :=
  (if x = y then 12 else 0) + 2 - graphA G x y - graphC G x y

theorem graphA_symm (G : SimpleGraph V) (x y : V) : graphA G x y = graphA G y x := by
  simp only [graphA, G.adj_comm x y]

theorem graphA_row (G : SimpleGraph V) (x : V) :
    ∑ y, graphA G x y = (G.degree x : ℤ) := by
  simp only [graphA, Finset.sum_boole]
  congr 2
  ext y
  simp

theorem graphC_card (G : SimpleGraph V) (x y : V) :
    graphC G x y = ((G.neighborSet x ∩ G.neighborSet y).ncard : ℤ) := by
  have h (z : V) : graphA G x z * graphA G z y =
      (if G.Adj x z ∧ G.Adj y z then 1 else 0 : ℤ) := by
    rw [graphA_symm G z y]
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [graphA, hx, hy]
  simp only [graphC, h]
  rw [Finset.sum_boole]
  have hset : (↑(Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)) : Set V) =
      G.neighborSet x ∩ G.neighborSet y := by ext z; simp
  rw [← hset, Set.ncard_coe_finset]

theorem graphC_diag (G : SimpleGraph V) (x : V) :
    graphC G x x = (G.degree x : ℤ) := by
  rw [← graphA_row G x]
  apply Finset.sum_congr rfl
  intro z _
  rw [graphA_symm G z x]
  by_cases h : G.Adj x z <;> simp [graphA, h]

theorem graphC_symm (G : SimpleGraph V) (x y : V) : graphC G x y = graphC G y x := by
  simp only [graphC_card, Set.inter_comm]

theorem graphD_cast (G : SimpleGraph V) (hdeg : ∀ x, G.degree x ≤ 14) (x : V) :
    (graphD G x : ℤ) = 14 - (G.degree x : ℤ) := by
  simp only [graphD, Nat.cast_sub (hdeg x), Nat.cast_ofNat]

theorem graphC_row (G : SimpleGraph V) (x : V) :
    ∑ y, graphC G x y = ∑ z, graphA G x z * (G.degree z : ℤ) := by
  unfold graphC
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, graphA_row]

theorem graphC_assoc (G : SimpleGraph V) (x y : V) :
    (∑ z, graphA G x z * graphC G z y) =
      ∑ z, graphC G x z * graphA G z y := by
  simp only [graphC, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  ring

noncomputable def ofGraph (G : SimpleGraph V)
    (hpack : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1))
    (hdeg : ∀ x, G.degree x ≤ 14)
    (htotal : ∑ x : V, (14 - G.degree x) ≤ 6) : Data where
  a := graphA G
  d := graphD G
  e := graphE G
  a_cases x y := by by_cases h : G.Adj x y <;> simp [graphA, h]
  a_symm := graphA_symm G
  a_diag x := by simp [graphA]
  d_le x := Nat.sub_le _ _
  total := htotal
  a_row x := by rw [graphA_row, graphD_cast G hdeg]; ring
  e_nonneg x y := by
    by_cases hxy : x = y
    · subst y
      have ha : graphA G x x = 0 := by simp [graphA]
      rw [graphE, if_pos rfl, ha, graphC_diag]
      have hd : (G.degree x : ℤ) ≤ 14 := by exact_mod_cast hdeg x
      linarith
    · obtain ⟨h2, h1⟩ := hpack x y hxy
      rw [graphE, if_neg hxy, graphC_card]
      by_cases h : G.Adj x y
      · have := h1 h
        simp only [graphA, if_pos h]
        omega
      · simp only [graphA, if_neg h]
        omega
  e_symm x y := by simp only [graphE, eq_comm, graphA_symm G x y, graphC_symm G x y]
  e_diag x := by
    rw [graphE, if_pos rfl, graphC_diag, graphD_cast G hdeg]
    simp [graphA]
  off x y hxy := by
    change graphE G x y + graphA G x y + graphC G x y = 2
    rw [graphE, if_neg hxy]
    ring
  e_row x := by
    simp only [graphE, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [graphA_row, graphC_row]
    simp_rw [graphD_cast G hdeg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      graphA_row]
    ring
  comm x y := by
    have hleft : (∑ z, graphA G x z * graphE G z y) =
        12 * graphA G x y + 2 * (G.degree x : ℤ) - graphC G x y -
          ∑ z, graphA G x z * graphC G z y := by
      simp only [graphE, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ← Finset.sum_mul, graphA_row]
      change _ - graphC G x y - _ = _
      ring
    have hright : (∑ z, graphE G x z * graphA G z y) =
        12 * graphA G x y + 2 * (G.degree y : ℤ) - graphC G x y -
          ∑ z, graphC G x z * graphA G z y := by
      have hcol : ∑ z, graphA G z y = (G.degree y : ℤ) := by
        simp_rw [graphA_symm G _ y]
        exact graphA_row G y
      simp only [graphE, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum, hcol]
      rfl
    rw [hleft, hright, graphC_assoc, graphD_cast G hdeg, graphD_cast G hdeg]
    ring

end ConwayRepair

/-! Translation of the integer completion argument to the local graph criterion. -/

namespace ConwayRepair

open scoped Classical

theorem graph_admissible (G : SimpleGraph V)
    (hpack : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1))
    (hdeg : ∀ x, G.degree x ≤ 14)
    (htotal : ∑ x : V, (14 - G.degree x) ≤ 6)
    (hpos : 0 < ∑ x : V, (14 - G.degree x)) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u,
        (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v,
        (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1) := by
  let P := ofGraph G hpack hdeg htotal
  have hposP : 0 < ∑ x, P.d x := hpos
  obtain ⟨u, v, hne, ha, he, huz, hvz⟩ :=
    P.admissible P.regular_zero (fun s _ => P.private_exists s) hposP
  have hnot : ¬ G.Adj u v := by
    intro h
    have ha' : graphA G u v = 0 := ha
    simp [graphA, h] at ha'
  have hlocal (x y z : V) (hxy : ¬ G.Adj x y) (hxz : G.Adj x z)
      (hz : 1 ≤ P.e y z) :
      (G.neighborSet y ∩ G.neighborSet z).ncard ≤ if G.Adj y z then 0 else 1 := by
    have hyz : y ≠ z := by
      intro hyz
      subst z
      exact hxy hxz
    have he' : 1 ≤ graphE G y z := hz
    rw [graphE, if_neg hyz, graphC_card] at he'
    by_cases hyzad : G.Adj y z
    · simp only [graphA, if_pos hyzad] at he' ⊢
      omega
    · simp only [graphA, if_neg hyzad] at he' ⊢
      omega
  refine ⟨u, v, hne, hnot, ?_, ?_, ?_⟩
  · have he' : 1 ≤ graphE G u v := he
    rw [graphE, if_neg hne, graphC_card] at he'
    simp only [graphA, if_neg hnot] at he'
    omega
  · intro z hz
    have hadj : G.Adj u z := hz
    apply hlocal u v z hnot hadj
    apply huz z
    change graphA G u z = 1
    simp [graphA, hadj]
  · intro z hz
    have hadj : G.Adj v z := hz
    have hnotvu : ¬ G.Adj v u := fun h => hnot h.symm
    apply hlocal v u z hnotvu hadj
    apply hvz z
    change graphA G v z = 1
    simp [graphA, hadj]

end ConwayRepair

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H2_R1.H2 := by
  classical
  intro G _ hpack hdeg hdef
  have hs : (∑ x : ConwayRepair.V, (14 - G.degree x)) = 4 := hdef
  apply ConwayRepair.graph_admissible G hpack hdeg
  · rw [hs]
    decide
  · rw [hs]
    decide
