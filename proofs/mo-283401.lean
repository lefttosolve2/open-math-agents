import OMAStatements.S_mo_283401
import Mathlib

namespace P11j0Round

/-- Choosing `k` indices minimizing a sum beats any fractional choice with total at least `k`. -/
theorem frac_le {A : Type*} [Fintype A] [DecidableEq A] (m s : A → ℝ)
    (hm : ∀ a, 0 ≤ m a) (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∀ a, s a ≤ 1)
    (S : Finset A) (hk : (S.card : ℝ) ≤ ∑ a, s a)
    (hex : ∀ a ∈ S, ∀ b ∉ S, m a ≤ m b) :
    ∑ a ∈ S, m a ≤ ∑ a, s a * m a := by
  classical
  by_cases hS : S.Nonempty
  · set μ := S.sup' hS m
    have hle : ∀ a ∈ S, m a ≤ μ := fun a ha => Finset.le_sup' m ha
    have hge : ∀ b ∉ S, μ ≤ m b := by
      intro b hb
      exact Finset.sup'_le hS m (fun a ha => hex a ha b hb)
    have hsplit : ∑ a, s a * m a = ∑ a ∈ S, s a * m a + ∑ a ∈ Finset.univ \ S, s a * m a := by
      rw [← Finset.sum_add_sum_compl S]; rfl
    have hsplit2 : ∑ a, s a = ∑ a ∈ S, s a + ∑ a ∈ Finset.univ \ S, s a := by
      rw [← Finset.sum_add_sum_compl S]; rfl
    have h1 : ∑ a ∈ S, (1 - s a) * m a ≤ ∑ a ∈ S, (1 - s a) * μ :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hle a ha) (by linarith [hs1 a])
    have h2 : ∑ a ∈ Finset.univ \ S, s a * μ ≤ ∑ a ∈ Finset.univ \ S, s a * m a :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (hge a (Finset.mem_sdiff.mp ha).2) (hs0 a)
    have hμ : 0 ≤ μ := by
      obtain ⟨a, ha⟩ := hS; exact (hm a).trans (hle a ha)
    have h3 : ∑ a ∈ S, (1 - s a) ≤ ∑ a ∈ Finset.univ \ S, s a := by
      rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; linarith
    have e1 : ∑ a ∈ S, (1 - s a) * μ = (∑ a ∈ S, (1 - s a)) * μ := by rw [Finset.sum_mul]
    have e2 : ∑ a ∈ Finset.univ \ S, s a * μ = (∑ a ∈ Finset.univ \ S, s a) * μ := by
      rw [Finset.sum_mul]
    have e3 : ∑ a ∈ S, (1 - s a) * m a = ∑ a ∈ S, m a - ∑ a ∈ S, s a * m a := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
    have h4 := mul_le_mul_of_nonneg_right h3 hμ
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hs0 a) (hm a)

end P11j0Round

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx hx1 hs
  set s : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e with hsdef
  have hne : ∀ a, (E.filter (fun e => e.1 = a)).Nonempty := by
    intro a
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := (hs a).1
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have hmin : ∀ a, ∃ e ∈ E.filter (fun e => e.1 = a), ∀ e' ∈ E.filter (fun e => e.1 = a), w e ≤ w e' :=
    fun a => Finset.exists_min_image _ w (hne a)
  choose sel hsel hselmin using hmin
  have selE : ∀ a, sel a ∈ E := fun a => (Finset.mem_filter.mp (hsel a)).1
  have sel1 : ∀ a, (sel a).1 = a := fun a => (Finset.mem_filter.mp (hsel a)).2
  set m : A → ℝ := fun a => w (sel a) with hmdef
  have hm0 : ∀ a, 0 ≤ m a := fun a => hw _ (selE a)
  have hs0 : ∀ a, 0 ≤ s a := fun a => Finset.sum_nonneg fun e he => hx e (Finset.mem_filter.mp he).1
  have hs1 : ∀ a, s a ≤ 1 := fun a => (hs a).2
  have hsumx : ∑ e ∈ E, x e = ∑ a, s a := (Finset.sum_fiberwise E (fun e => e.1) x).symm
  have hsumxw : ∑ a, s a * m a ≤ ∑ e ∈ E, x e * w e := by
    rw [← Finset.sum_fiberwise E (fun e => e.1) (fun e => x e * w e)]
    apply Finset.sum_le_sum
    intro a _
    simp only [hsdef, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (hselmin a e he) (hx e (Finset.mem_filter.mp he).1)
  set k := Nat.floor (∑ e ∈ E, x e) with hkdef
  have hkA : k ≤ Fintype.card A := by
    apply Nat.floor_le_of_le
    rw [hsumx]
    calc ∑ a, s a ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => hs1 a
      _ = Fintype.card A := by simp
  have hpne : (Finset.univ.powersetCard k : Finset (Finset A)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hkA)
  obtain ⟨S, hS, hSmin⟩ := Finset.exists_min_image _ (fun S => ∑ a ∈ S, m a) hpne
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hex : ∀ a ∈ S, ∀ b ∉ S, m a ≤ m b := by
    intro a ha b hb
    by_contra hlt
    push Not at hlt
    have hmem : insert b (S.erase a) ∈ (Finset.univ.powersetCard k : Finset (Finset A)) := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, hScard]
      have : 0 < k := by rw [← hScard]; exact Finset.card_pos.mpr ⟨a, ha⟩
      omega
    have := hSmin _ hmem
    rw [Finset.sum_insert (fun h => hb (Finset.mem_of_mem_erase h))] at this
    have e := Finset.sum_erase_add S m ha
    linarith
  have hkle : (S.card : ℝ) ≤ ∑ a, s a := by
    rw [hScard, ← hsumx]
    exact Nat.floor_le (Finset.sum_nonneg fun e he => hx e he)
  have hkey := P11j0Round.frac_le m s hm0 hs0 hs1 S hkle hex
  have hinj : Set.InjOn sel S := by
    intro a _ b _ hab
    rw [← sel1 a, ← sel1 b, hab]
  refine ⟨S.image sel, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact selE a
  · intro a
    apply Finset.card_le_one.mpr
    intro e1 h1 e2 h2
    obtain ⟨h1, h1a⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2, h2a⟩ := Finset.mem_filter.mp h2
    obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a2, _, rfl⟩ := Finset.mem_image.mp h2
    rw [sel1] at h1a h2a
    rw [h1a, h2a]
  · rw [Finset.card_image_of_injOn hinj, hScard]
  · rw [Finset.sum_image hinj]
    exact hkey.trans hsumxw
