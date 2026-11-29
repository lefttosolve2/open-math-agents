import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2.H1 := by
  intro p d hp
  have hp0 : 0 < p := by omega
  induction d with
  | zero =>
      have hset :
          (Finset.range (p ^ 0)).filter
            (fun c => ∀ r ∈ Finset.range 0, 2 * ((c / p ^ r) % p) < p) = {0} := by
        ext c
        simp [Nat.pow_zero]
      simp [hset, Nat.pow_zero]
  | succ d ih =>
      let good := (Finset.range p).filter (fun a => 2 * a < p)
      let prev := (Finset.range (p ^ d)).filter
        (fun b => ∀ r ∈ Finset.range d, 2 * ((b / p ^ r) % p) < p)
      let cur := (Finset.range (p ^ (d + 1))).filter
        (fun c => ∀ r ∈ Finset.range (d + 1), 2 * ((c / p ^ r) % p) < p)
      let f : ℕ → ℕ × ℕ := fun c => (c % p, c / p)
      have hgood : good.card = (p + 1) / 2 := by
        have hiff (a : ℕ) : a < (p + 1) / 2 ↔ 2 * a < p := by
          rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have : good = Finset.range ((p + 1) / 2) := by
          ext a
          simp only [good, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, h2⟩
            exact (hiff a).mpr h2
          · intro ha
            exact ⟨Nat.lt_of_lt_of_le ha (Nat.div_le_self _ _), (hiff a).mp ha⟩
        simp [this]
      have hinj : Set.InjOn f cur := by
        intro c hc d' hd hcd
        have hmod : c % p = d' % p := congrArg Prod.fst hcd
        have hdiv : c / p = d' / p := congrArg Prod.snd hcd
        have hc' : c = c % p + p * (c / p) := (Nat.mod_add_div c p).symm
        have hd' : d' = d' % p + p * (d' / p) := (Nat.mod_add_div d' p).symm
        rw [hmod, hdiv] at hc'
        exact hc'.trans hd'.symm
      have himg : cur.image f ⊆ good ×ˢ prev := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hcR, hcF⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp0), ?_⟩
          simpa [Nat.pow_zero, Nat.div_one] using hcF 0 (by simp)
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [Finset.mem_range] at hcR ⊢
            have : c < p * p ^ d := by
              simpa [Nat.pow_succ, Nat.mul_comm] using hcR
            exact Nat.div_lt_of_lt_mul this
          · intro r hr
            have hcond := hcF (r + 1) (by
              rw [Finset.mem_range] at hr ⊢
              omega)
            simpa [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using hcond
      calc
        cur.card = (cur.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (good ×ˢ prev).card := Finset.card_le_card himg
        _ = good.card * prev.card := Finset.card_product
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := by
            rw [hgood]
            exact Nat.mul_le_mul_left _ ih
        _ = ((p + 1) / 2) ^ (d + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
