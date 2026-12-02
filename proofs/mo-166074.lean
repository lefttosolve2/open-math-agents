import OMAStatements.S_mo_166074
import Mathlib

namespace OMA.W284B
open OMA.S_mo_166074

def C5 : SimpleGraph (Fin 5) where
  Adj a b := (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val
  symm := ⟨fun (a b : Fin 5) (h : (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) => Or.symm h⟩
  loopless := ⟨fun (a : Fin 5) (h : (a.val + 1) % 5 = a.val ∨ (a.val + 1) % 5 = a.val) => by
    have := a.isLt; rcases h with h | h <;> omega⟩

def P3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + b.val = 1 ∨ a.val + b.val = 3
  symm := ⟨fun (a b : Fin 3) (h : a.val + b.val = 1 ∨ a.val + b.val = 3) => by
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)⟩
  loopless := ⟨fun (a : Fin 3) (h : a.val + a.val = 1 ∨ a.val + a.val = 3) => by
    rcases h with h | h <;> omega⟩

theorem top_of {H : SimpleGraph (Fin 3)} (f : H ↪g (⊤ : SimpleGraph (Fin 5))) : H = ⊤ := by
  ext a b
  rw [← f.map_adj_iff]
  simp [f.injective.ne_iff]

theorem bot_of {H : SimpleGraph (Fin 3)} (f : H ↪g (⊥ : SimpleGraph (Fin 5))) : H = ⊥ := by
  ext a b
  rw [← f.map_adj_iff]
  simp

theorem noTop (f : (⊤ : SimpleGraph (Fin 3)) ↪g C5) : False := by
  have h01 := f.map_adj_iff.2 (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
  have h12 := f.map_adj_iff.2 (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
  have h02 := f.map_adj_iff.2 (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by simp)
  simp only [C5] at h01 h12 h02
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt
  omega

theorem noBot (f : (⊥ : SimpleGraph (Fin 3)) ↪g C5) : False := by
  have h01 := (f.map_adj_iff (v := 0) (w := 1)).not.2 (by simp)
  have h12 := (f.map_adj_iff (v := 1) (w := 2)).not.2 (by simp)
  have h02 := (f.map_adj_iff (v := 0) (w := 2)).not.2 (by simp)
  have d01 : (f 0).val ≠ (f 1).val := fun h => absurd (f.injective (Fin.ext h)) (by decide)
  have d12 : (f 1).val ≠ (f 2).val := fun h => absurd (f.injective (Fin.ext h)) (by decide)
  have d02 : (f 0).val ≠ (f 2).val := fun h => absurd (f.injective (Fin.ext h)) (by decide)
  simp only [C5] at h01 h12 h02
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt
  omega

theorem mk (H : SimpleGraph (Fin 3)) (G : SimpleGraph (Fin 5)) (a b c : Fin 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (e01 : G.Adj a b ↔ H.Adj 0 1)
    (e12 : G.Adj b c ↔ H.Adj 1 2) (e02 : G.Adj a c ↔ H.Adj 0 2) : Nonempty (H ↪g G) := by
  have e10 : G.Adj b a ↔ H.Adj 1 0 := by rw [G.adj_comm, H.adj_comm]; exact e01
  have e21 : G.Adj c b ↔ H.Adj 2 1 := by rw [G.adj_comm, H.adj_comm]; exact e12
  have e20 : G.Adj c a ↔ H.Adj 2 0 := by rw [G.adj_comm, H.adj_comm]; exact e02
  refine ⟨⟨⟨![a, b, c], ?_⟩, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i j
    show G.Adj (![a, b, c] i) (![a, b, c] j) ↔ H.Adj i j
    fin_cases i <;> fin_cases j <;> simp [e01, e12, e02, e10, e21, e20]

theorem tri0 (G : SimpleGraph (Fin 5))
    (ht : ∀ a b c, a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c)
    (b c : Fin 5) (hbc : b ≠ c) (hb : G.Adj 0 b) (hc : G.Adj 0 c) :
    Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g G) :=
  mk _ G 0 b c hb.ne hbc hc.ne (by simp [hb]) (by simp [ht b 0 c hbc hb.symm hc]) (by simp [hc])

theorem step (G : SimpleGraph (Fin 5))
    (x y z : Fin 5) (h0x : (0 : Fin 5) ≠ x) (h0y : (0 : Fin 5) ≠ y) (h0z : (0 : Fin 5) ≠ z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : ¬ G.Adj 0 x) (hy : ¬ G.Adj 0 y) (hz : ¬ G.Adj 0 z) :
    Nonempty ((⊥ : SimpleGraph (Fin 3)) ↪g G) ∨ Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g G) := by
  by_cases a1 : G.Adj x y
  · by_cases a2 : G.Adj y z
    · by_cases a3 : G.Adj x z
      · exact Or.inr (mk _ G x y z hxy hyz hxz (by simp [a1]) (by simp [a2]) (by simp [a3]))
      · exact Or.inl (mk _ G 0 x z h0x hxz h0z (by simp [hx]) (by simp [a3]) (by simp [hz]))
    · exact Or.inl (mk _ G 0 y z h0y hyz h0z (by simp [hy]) (by simp [a2]) (by simp [hz]))
  · exact Or.inl (mk _ G 0 x y h0x hxy h0y (by simp [hx]) (by simp [a1]) (by simp [hy]))

theorem unav : Unavoidable 3 5 3 ![⊥, ⊤, P3] := by
  intro G
  by_cases hc : ∃ a b c, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c
  · obtain ⟨a, b, c, hac, hab, hbc, hnac⟩ := hc
    refine ⟨2, mk _ G a b c hab.ne hbc.ne hac ?_ ?_ ?_⟩ <;> simp [P3, hab, hbc, hnac]
  · push Not at hc
    have ht : ∀ a b c, a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c :=
      fun a b c h1 h2 h3 => hc a b c h1 h2 h3
    have key : Nonempty ((⊥ : SimpleGraph (Fin 3)) ↪g G) ∨
        Nonempty ((⊤ : SimpleGraph (Fin 3)) ↪g G) := by
      by_cases h1 : G.Adj 0 1 <;> by_cases h2 : G.Adj 0 2 <;> by_cases h3 : G.Adj 0 3 <;>
        by_cases h4 : G.Adj 0 4 <;>
        first
        | exact Or.inr (tri0 G ht 1 2 (by decide) h1 h2)
        | exact Or.inr (tri0 G ht 1 3 (by decide) h1 h3)
        | exact Or.inr (tri0 G ht 1 4 (by decide) h1 h4)
        | exact Or.inr (tri0 G ht 2 3 (by decide) h2 h3)
        | exact Or.inr (tri0 G ht 2 4 (by decide) h2 h4)
        | exact Or.inr (tri0 G ht 3 4 (by decide) h3 h4)
        | exact step G 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) h1 h2 h3
        | exact step G 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) h1 h2 h4
        | exact step G 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) h1 h3 h4
        | exact step G 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) h2 h3 h4
    rcases key with k | k
    · exact ⟨0, k⟩
    · exact ⟨1, k⟩

end OMA.W284B

open OMA.S_mo_166074 OMA.W284B in
theorem OMA.solution : type_of% @OMA.S_mo_166074.main := by
  refine ⟨⟨_, unav⟩, ?_⟩
  rintro t ⟨H, hU⟩
  by_contra hlt
  push Not at hlt
  by_cases hT : ∃ i, H i = ⊤
  · by_cases hB : ∃ j, H j = ⊥
    · obtain ⟨i, hi⟩ := hT
      obtain ⟨j, hj⟩ := hB
      have hij : i ≠ j := by
        rintro rfl
        have := congrArg (fun G : SimpleGraph (Fin 3) => G.Adj 0 1) (hi.symm.trans hj)
        simp at this
      obtain ⟨k, ⟨f⟩⟩ := hU C5
      have hk : k = i ∨ k = j := by
        by_contra hne
        push Not at hne
        have := Fin.val_ne_of_ne hne.1
        have := Fin.val_ne_of_ne hne.2
        have := Fin.val_ne_of_ne hij
        omega
      rcases hk with rfl | rfl
      · rw [hi] at f; exact noTop f
      · rw [hj] at f; exact noBot f
    · push Not at hB
      obtain ⟨k, ⟨f⟩⟩ := hU ⊥
      exact hB k (bot_of f)
  · push Not at hT
    obtain ⟨k, ⟨f⟩⟩ := hU ⊤
    exact hT k (top_of f)
