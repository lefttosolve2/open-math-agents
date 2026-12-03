import OMAStatements.S_arxiv_2312_12779

open Finset OMA.S_arxiv_2312_12779

namespace OMA.X_arxiv_2312_12779

private theorem card_interval (n : ℕ) : (Ico (0 : ℤ) (n : ℤ)).card = n := by simp

end OMA.X_arxiv_2312_12779

open OMA.X_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  let H := Ico (0 : ℤ) (N : ℤ)
  let Y := Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ)
  have hup : (incidences N).card ≤ (H ×ˢ (H ×ˢ Y)).card := by
    apply card_le_card_of_injOn (fun p => (p.1.1,p.2.1,p.1.2))
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hp
      change ((x,y),(u,v)) ∈ incidences N at hp
      change (x,u,y) ∈ H ×ˢ (H ×ˢ Y)
      simp only [incidences, grid, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1.1.1, hp.1.2.1, hp.1.1.2⟩
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hp ⟨⟨x',y'⟩,⟨u',v'⟩⟩ hp' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hp').2
      change v - y = (u - x)^2 at h₁
      change v' - y = (u - x)^2 at h₂
      have h : v = v' := by omega
      rw [h]
  constructor
  swap
  · simp only [H,Y,card_product,card_interval] at hup
    convert hup using 1 <;> ring
  by_cases hN : N = 0
  · simp [hN]
  let m := (N + 1) / 2
  let h := (N^2 + 1) / 2
  let H' := Ico (0 : ℤ) (m : ℤ)
  let Y' := Ico (0 : ℤ) (h : ℤ)
  have hm : N ≤ 2*m := by dsimp [m]; omega
  have hh : N^2 ≤ 2*h := by dsimp [h]; omega
  have hlow : (H' ×ˢ (H' ×ˢ Y')).card ≤ (incidences N).card := by
    let f (p : ℤ × ℤ × ℤ) := ((p.1,p.2.2),(p.2.1,p.2.2+(p.2.1-p.1)^2))
    apply card_le_card_of_injOn f
    · rintro ⟨x,u,y⟩ hp
      have hp' : x ∈ H' ∧ u ∈ H' ∧ y ∈ Y' := by simpa using hp
      obtain ⟨hx,hu,hy⟩ := hp'
      have hx' := mem_Ico.mp hx
      have hu' := mem_Ico.mp hu
      have hy' := mem_Ico.mp hy
      have hm' : 2 * (m : ℤ) - 2 ≤ (N : ℤ) - 1 := by dsimp [m]; omega
      have hh' : 2 * (h : ℤ) - 2 ≤ (N : ℤ)^2 - 1 := by
        have ih : 2*h ≤ N^2+1 := by dsimp [h]; omega
        have hn : 2*(h : ℤ) ≤ (N : ℤ)^2+1 := by exact_mod_cast ih
        omega
      have hNg : (1 : ℤ) ≤ N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
      have hab : |2 * (u-x)| ≤ (N : ℤ) - 1 := by
        rw [abs_le]
        constructor <;> omega
      have hs : (2 * (u-x))^2 ≤ ((N : ℤ)-1)^2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (by omega : 0 ≤ (N : ℤ)-1)])
      have hxy : y + (u-x)^2 < (N : ℤ)^2 := by
        nlinarith only [hs, hh', hy'.2, hNg, sq_nonneg (N : ℤ)]
      have hcast : (((N^2 : ℕ) : ℤ)) = (N : ℤ)^2 := by norm_cast
      change ((x,y),(u,y+(u-x)^2)) ∈ incidences N
      simp only [incidences, grid, mem_filter, mem_product, mem_Ico, hcast]
      exact ⟨⟨⟨⟨hx'.1, by omega⟩, ⟨hy'.1, by nlinarith [sq_nonneg (u-x)]⟩⟩,
        ⟨⟨hu'.1, by omega⟩, ⟨by nlinarith only [hy'.1, sq_nonneg (u-x)], hxy⟩⟩⟩, by ring⟩
    · rintro ⟨x,u,y⟩ _ ⟨x',u',y'⟩ _ he
      change ((x,y),(u,y+(u-x)^2)) = ((x',y'),(u',y'+(u'-x')^2)) at he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.1.1, he.2.1, he.1.2⟩
  have hc : m * (m * h) ≤ (incidences N).card := by
    simpa [H',Y',card_product,card_interval] using hlow
  calc
    N^4 = N * (N * N^2) := by ring
    _ ≤ (2*m) * ((2*m) * (2*h)) := Nat.mul_le_mul hm (Nat.mul_le_mul hm hh)
    _ = 8 * (m * (m * h)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc
