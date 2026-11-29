import OMAStatements.S_mo_481268
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481268.main) := by
  rintro ⟨A,f,_,rep⟩
  have bounded (r : ℤ) : ∃ l : ℤ, ∀ a : A,
      a.val % 4 = r → a.val + (f a : ℤ)^2 ≤ 0 → l ≤ a.val := by
    by_cases used : ∃ b : A, b.val % 4 = r
    · obtain ⟨b,hb⟩ := used
      refine ⟨b.val-4*((f b:ℤ)+|b.val|+8),?_⟩
      intro a ha small
      by_contra! far
      let d := (b.val-a.val)/4
      have diff : 4*d = b.val-a.val := by dsimp [d]; omega
      have hbabs := neg_abs_le b.val
      have dlarge : (f b:ℤ)+|b.val|+8 ≤ d := by omega
      have hd : 8 ≤ d := by have := abs_nonneg b.val; omega
      have hu : (f a:ℤ) ≤ d+1 := by
        by_contra! e
        have sqle := pow_le_pow_left₀ (show (0:ℤ) ≤ d+1 by omega) e.le 2
        nlinarith [sq_nonneg (d-3),abs_nonneg b.val,show (0:ℤ) ≤ f b by positivity]
      have hv : (f b:ℤ) ≤ d-1 := by have := abs_nonneg b.val; omega
      let u := (d+1).toNat
      let v := (d-1).toNat
      have eu : (u:ℤ) = d+1 := Int.toNat_of_nonneg (by omega)
      have ev : (v:ℤ) = d-1 := Int.toNat_of_nonneg (by omega)
      have common : a.val + (u:ℤ)^2 = b.val + (v:ℤ)^2 := by rw [eu,ev]; nlinarith
      obtain ⟨p,_,unique⟩ := rep (a.val + (u:ℤ)^2)
      have e₁ := unique (a,u) ⟨by exact_mod_cast (hu.trans_eq eu.symm),rfl⟩
      have e₂ := unique (b,v) ⟨by exact_mod_cast (hv.trans_eq ev.symm),common⟩
      have same := congrArg (fun q : A × ℕ => q.1.val) (e₁.trans e₂.symm)
      change a.val = b.val at same
      omega
    · push_neg at used
      exact ⟨0,fun a h _ => (used a h).elim⟩
  obtain ⟨l₀,h₀⟩ := bounded 0
  obtain ⟨l₁,h₁⟩ := bounded 1
  obtain ⟨l₂,h₂⟩ := bounded 2
  obtain ⟨l₃,h₃⟩ := bounded 3
  let z := min (min l₀ l₁) (min l₂ (min l₃ 0)) - 1
  obtain ⟨⟨a,k⟩,⟨threshold,eq⟩,_⟩ := rep z
  change z = a.val + (k:ℤ)^2 at eq
  change f a ≤ k at threshold
  have sqle := pow_le_pow_left₀ (show (0:ℤ) ≤ f a by positivity)
    (show (f a:ℤ) ≤ k by exact_mod_cast threshold) 2
  have small : a.val + (f a:ℤ)^2 ≤ 0 := by dsimp [z] at eq; omega
  have ha : a.val ≤ z := by nlinarith [sq_nonneg (k:ℤ)]
  have r : a.val%4 = 0 ∨ a.val%4 = 1 ∨ a.val%4 = 2 ∨ a.val%4 = 3 := by omega
  dsimp [z] at ha
  rcases r with r|r|r|r
  · have := h₀ a r small; omega
  · have := h₁ a r small; omega
  · have := h₂ a r small; omega
  · have := h₃ a r small; omega
