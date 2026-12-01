import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2

-- Reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1 of step Erdos1182.erdos_1182.variants.small_values.R2.H2
-- Credit: @ndispenza1-maker

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1

open SimpleGraph

/-- n = 7, first mask. -/
def H1 : Prop :=
  let G : SimpleGraph (Fin 7) := { Adj := fun i j => i ≠ j ∧ (8757838336).testBit ((min i j).val*7+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
  let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
  ∃ A : ℕ → List ℕ, 0∈A 0 ∧ A (2*7-1)=[] ∧ ∀ k<2*7-1, ∀ p∈A k, ∀ s : Fin (2^k),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin 7 ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈A (k+1), ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val

/-- n = 7, second mask. -/
def H2 : Prop :=
  let G : SimpleGraph (Fin 7) := { Adj := fun i j => i ≠ j ∧ (33688088).testBit ((min i j).val*7+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
  let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
  ∃ A : ℕ → List ℕ, 0∈A 0 ∧ A (2*7-1)=[] ∧ ∀ k<2*7-1, ∀ p∈A k, ∀ s : Fin (2^k),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin 7 ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈A (k+1), ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val

/-- Every other n. -/
def H3 : Prop := ∀ k : Fin 6, k ≠ 0 →
  let n := k.val+7
  let masks := (![[8757838336,33688088],[36169948434793600,70781333153792],[2251801971660822],[618970019714747783169716278,72057645653176374],[158495020111019088292975255562,9444734656926049394710],[14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302]] : Fin 6 → List ℕ) k
  ∀ m ∈ masks,
    let G : SimpleGraph (Fin n) := { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*n+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ }
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    ∃ A : ℕ → List ℕ, 0∈A 0 ∧ A (2*n-1)=[] ∧ ∀ k<2*n-1, ∀ p∈A k, ∀ s : Fin (2^k),
      let S := fun i : ℕ => s.val.testBit i = true
      let E := fun i j : Fin (k+1) =>
        if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
        else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
      (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
      (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
      (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
      ∃ b∈A (k+1), ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val

/-- A single-element mask list. -/
lemma one (P : ℕ → Prop) (h : P 8757838336) : ∀ m ∈ ([8757838336] : List ℕ), P m := by
  intro m hm
  have hm1 : m = 8757838336 := by simpa using hm
  subst hm1
  exact h

/-- Two masks, one statement. -/
lemma two (P : ℕ → Prop) (h1 : P 8757838336) (h2 : P 33688088) :
    ∀ m ∈ ([8757838336, 33688088] : List ℕ), P m := by
  intro m hm
  have hm2 : m = 8757838336 ∨ m = 33688088 := by simpa using hm
  rcases hm2 with rfl | rfl
  · exact h1
  · exact h2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2.H2 := by
  intro h1 h2 h3 k
  by_cases hk : k = 0
  · subst hk
    unfold H1 at h1
    unfold H2 at h2
    rw [show (![[8757838336,33688088],[36169948434793600,70781333153792],[2251801971660822],[618970019714747783169716278,72057645653176374],[158495020111019088292975255562,9444734656926049394710],[14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302]] : Fin 6 → List ℕ) 0 = [8757838336, 33688088] from rfl]
    exact two _ h1 h2
  · exact h3 k hk

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1
