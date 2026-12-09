import OMAStatements.S_mo_172173

open CategoryTheory Opposite

namespace OMA.Aux172173

def P : ℕᵒᵖ ⥤ Type where
  obj n := Fin n.unop → Bool
  map {m n} f := TypeCat.ofHom (fun x i => x (Fin.castLE (leOfHom f.unop) i))
  map_id n := by
    ext x i
    rfl
  map_comp f g := by
    ext x i
    rfl

def sec (x : ℕ → Bool) : P.sections :=
  ⟨fun j i => x i.val, by
    intro j j' f
    funext i
    rfl⟩

end OMA.Aux172173

theorem OMA.solution : type_of% @OMA.S_mo_172173.main := by
  classical
  refine ⟨OMA.Aux172173.P, Bool, ?_⟩
  intro hsurj
  let G : OMA.Aux172173.P.sections → Bool := fun s =>
    decide (∃ N : ℕ, ∀ m ≥ N, s.1 (op (m + 1)) (Fin.last m) = false)
  obtain ⟨⟨n, h⟩, hg⟩ := hsurj G
  have h0 := congrFun hg (OMA.Aux172173.sec (fun _ => false))
  have h1 := congrFun hg (OMA.Aux172173.sec (fun m => decide (n ≤ m)))
  have e : (OMA.Aux172173.sec (fun _ => false)).1 (op n)
      = (OMA.Aux172173.sec (fun m => decide (n ≤ m))).1 (op n) := by
    funext i
    have hi : i.val < n := i.isLt
    have : ¬ n ≤ i.val := by omega
    simp [OMA.Aux172173.sec, this]
  have g0 : G (OMA.Aux172173.sec (fun _ => false)) = true := by
    simp only [G, decide_eq_true_eq]
    exact ⟨0, fun m _ => rfl⟩
  have g1 : G (OMA.Aux172173.sec (fun m => decide (n ≤ m))) = false := by
    simp only [G, decide_eq_false_iff_not, not_exists, not_forall]
    intro N
    refine ⟨max N n, le_max_left _ _, ?_⟩
    have : n ≤ max N n := le_max_right _ _
    simp [OMA.Aux172173.sec, this]
  simp only at h0 h1
  rw [g0] at h0
  rw [g1] at h1
  rw [e] at h0
  rw [h0] at h1
  exact Bool.noConfusion h1
