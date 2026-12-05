import OMAReductions.R_mo_306499_R1

open OMA.S_mo_306499

namespace OMA.ExpDivisorFormula

-- The gcd decomposition for equal powers forces d to divide g when a
-- itself is not a proper power.
private lemma classify {a g b d : ℕ} (primitive : ∀ r k : ℕ, r^k = a → k = 1)
    (hg : 0 < g) (hd : 0 < d) (he : b^d = a^g) :
    ∃ e, g = e*d ∧ b = a^e := by
  obtain ⟨r,hr,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hg.ne') he.symm
  have hx := primitive r _ hr.symm
  have hy := Nat.div_mul_cancel (Nat.gcd_dvd_right g d)
  rw [hx,one_mul] at hy
  have hdiv : d ∣ g := hy ▸ Nat.gcd_dvd_left g d
  obtain ⟨e,heq⟩ := hdiv
  have hprod : g = e*d := heq.trans (Nat.mul_comm _ _)
  refine ⟨e,hprod,Nat.pow_left_injective hd.ne' ?_⟩
  change b^d = (a^e)^d
  rw [← pow_mul,← hprod,he]

private lemma member {n x : ℕ} : x ∈ expDivisors n ↔
    x ≠ n ∧ ∃ b d : ℕ, b ≤ n ∧ d ≤ n ∧ b^d = n ∧ (x = b ∨ x = d) := by
  simp [expDivisors,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_product,
    and_assoc, and_left_comm, and_comm]

theorem result : OMA.R_mo_306499_R1.H1 := by
  intro a g hp
  have ha : 1 < a := by
    by_contra! h
    have h01 : a = 0 ∨ a = 1 := by omega
    rcases h01 with rfl | rfl
    · have := hp 0 2 (by decide); omega
    · have := hp 1 2 (by decide); omega
  by_cases hg0 : g = 0
  · simp [hg0,t]
  have hg : 0 < g := Nat.pos_of_ne_zero hg0
  have big : g < a^g := Nat.lt_pow_self ha
  have large : 1 < a^g := one_lt_pow₀ ha hg0
  unfold t
  rw [if_neg (by omega)]
  congr 1
  ext x
  rw [member,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨hne,b,d,_,_,he,hx⟩
    have hd : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
    obtain ⟨e,hm,rfl⟩ := classify hp hg hd he
    have hepos : 0 < e := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hm; omega
    rcases hx with rfl | rfl
    · right
      refine ⟨e,Nat.mem_properDivisors.mpr ⟨⟨d,hm⟩,?_⟩,rfl⟩
      have hel := Nat.le_of_dvd hg (show e ∣ g from ⟨d,hm⟩)
      exact lt_of_le_of_ne hel (fun h => hne (congrArg (a ^ ·) h))
    · exact Or.inl (Nat.mem_divisors.mpr ⟨⟨e,hm.trans (Nat.mul_comm _ _)⟩,hg0⟩)
  · have pair (e d : ℕ) (hm : g = e*d) : a^e ≤ a^g ∧ d ≤ a^g ∧ (a^e)^d = a^g := by
      have he : e ∣ g := ⟨d,hm⟩
      have hd : d ∣ g := ⟨e,hm.trans (Nat.mul_comm _ _)⟩
      exact ⟨Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd hg he),
        (Nat.le_of_dvd hg hd).trans big.le, by rw [← pow_mul,← hm]⟩
    rintro (hx | ⟨e,he,rfl⟩)
    · obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hx
      obtain ⟨e,he⟩ := hd
      have hm := he.trans (Nat.mul_comm _ _)
      obtain ⟨h₁,h₂,h₃⟩ := pair e x hm
      exact ⟨(lt_of_le_of_lt (Nat.le_of_dvd hg ⟨e,he⟩) big).ne,
        a^e,x,h₁,h₂,h₃,Or.inr rfl⟩
    · obtain ⟨⟨d,hm⟩,helt⟩ := Nat.mem_properDivisors.mp he
      obtain ⟨h₁,h₂,h₃⟩ := pair e d hm
      exact ⟨(Nat.pow_lt_pow_right ha helt).ne,a^e,d,h₁,h₂,h₃,Or.inl rfl⟩

end OMA.ExpDivisorFormula

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := OMA.ExpDivisorFormula.result
