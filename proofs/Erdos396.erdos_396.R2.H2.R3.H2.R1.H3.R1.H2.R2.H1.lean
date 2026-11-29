import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Finset.Prod

noncomputable def lowBox (p d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (p ^ d)).filter (fun c =>
      ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)

theorem mem_lowBox {p d c : ℕ} :
    c ∈ lowBox p d ↔ c < p^d ∧ ∀ r < d, 2 * ((c / p^r) % p) < p := by
  classical
  simp [lowBox]

theorem lowBox_count (p d : ℕ) (hp : 2 ≤ p) :
    (lowBox p d).card ≤ ((p + 1) / 2) ^ d := by
  classical
  induction d with
  | zero => simp [lowBox]
  | succ d ih =>
    have hcard : (lowBox p (d+1)).card ≤ ((Finset.range ((p+1)/2)) ×ˢ lowBox p d).card := by
      apply Finset.card_le_card_of_injOn (f := fun c : ℕ => (c%p,c/p))
      · intro c hc
        obtain ⟨hc₁,hc₂⟩ := mem_lowBox.mp hc
        have hzero := hc₂ 0 (by omega)
        simp at hzero
        change (c%p,c/p) ∈ (Finset.range ((p+1)/2)) ×ˢ lowBox p d
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), mem_lowBox.mpr ⟨?_,?_⟩⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).2
          simpa [pow_succ] using hc₁
        · intro r hr
          have hh := hc₂ (r+1) (by omega)
          simpa [Nat.div_div_eq_div_mul, pow_succ'] using hh
      · intro x hx y hy hxy
        have hm : x%p = y%p := congrArg Prod.fst hxy
        have hd : x/p = y/p := congrArg Prod.snd hxy
        have h₁ := Nat.mod_add_div x p
        rw [hm,hd] at h₁
        exact h₁.symm.trans (Nat.mod_add_div y p)
    calc
      (lowBox p (d+1)).card ≤ ((Finset.range ((p+1)/2)) ×ˢ lowBox p d).card := hcard
      _ = ((p+1)/2)*(lowBox p d).card := by simp
      _ ≤ ((p+1)/2)*(((p+1)/2)^d) := Nat.mul_le_mul_left _ ih
      _ = ((p+1)/2)^(d+1) := by rw [pow_succ']

theorem low_count (p d : ℕ) (hp : 2 ≤ p) :
    ((Finset.range (p ^ d)).filter (fun c =>
      ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d := by
  have he : (Finset.range (p ^ d)).filter (fun c =>
      ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p) = lowBox p d := by
    ext c
    simp [mem_lowBox]
  rw [he]
  exact lowBox_count p d hp



theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2.H1 := by
  intro p d hp
  exact low_count p d hp
