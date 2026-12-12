import OMAStatements.S_mo_515582
import Mathlib

/-!
# Two Rosati eigenvalues and the common factor

For an isogeny and its adjoint the two involutions intertwine. The
images of one minus each involution are matched by mutually inverse
maps, while the images for the other sign have multiplier three.
Check the strict genus-two examples by direct finite-field computation.
-/

namespace OMA.P515582
open OMA.S_mo_515582
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
lemma examples :
    dataOK 3 17 11 24 ∧ dataOK 24 15 17 24 ∧ velu 3 17 12 13 24 15 ∧
    dataOK 0 1 0 36 ∧ dataOK 9 5 28 36 ∧ velu 0 1 3 11 9 5 := by
  unfold dataOK velu
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end OMA.P515582

namespace OMA.P515582
open OMA.S_mo_515582
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma intertwine (u : A →+ B) (v : B →+ A) (a : A) :
    refl v u (u a) = u (refl u v a) := by
  simp [OMA.S_mo_515582.refl]

lemma twice (u : A →+ B) (v : B →+ A) (hu : Function.Surjective u)
    (h : ∀ a, refl u v (refl u v a) = a) (b : B) :
    refl v u (refl v u b) = b := by
  obtain ⟨a,rfl⟩ := hu b
  rw [intertwine,intertwine,h]

lemma factors (u : A →+ B) (v : B →+ A)
    (h : ∀ a, refl u v (refl u v a) = a) (a : A) :
    let S := refl u v
    v (u (a-S a)) = a-S a ∧ v (u (a+S a)) = 3 • (a+S a) := by
  intro S
  have eq (x : A) : v (u x) = S x + 2 • x := by
    simp [S,OMA.S_mo_515582.refl]
  have ht : S (S a) = a := h a
  constructor
  · rw [eq,map_sub,ht]; abel
  · rw [eq,map_add,ht]; abel

lemma bijective (u : A →+ B) (v : B →+ A) (hu : Function.Surjective u)
    (h : ∀ a, refl u v (refl u v a) = a) :
    Set.BijOn u (Set.range fun a => a - refl u v a)
      (Set.range fun b => b - refl v u b) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨u a,by simp only [intertwine,map_sub]⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    have hx := congrArg v he
    rwa [(factors u v h a).1,(factors u v h b).1] at hx
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hu b
    exact ⟨_,⟨a,rfl⟩,by simp only [map_sub,intertwine]⟩

end OMA.P515582

open OMA.P515582

theorem OMA.solution : type_of% @OMA.S_mo_515582.main := by
  refine ⟨?_,examples⟩
  intro A B _ _ u v hu hv S T h
  have ht := twice u v hu h
  refine ⟨ht,intertwine u v,intertwine v u,bijective u v hu h,
    factors u v h,factors v u ht,?_,?_⟩
  · constructor
    · intro e b
      obtain ⟨a,rfl⟩ := hu b
      exact (intertwine u v a).trans (congrArg u (e a))
    · intro e a
      obtain ⟨b,rfl⟩ := hv a
      exact (intertwine v u b).trans (congrArg v (e b))
  · constructor
    · intro e b
      obtain ⟨a,rfl⟩ := hu b
      exact (intertwine u v a).trans ((congrArg u (e a)).trans (map_neg u a))
    · intro e a
      obtain ⟨b,rfl⟩ := hv a
      exact (intertwine v u b).trans ((congrArg v (e b)).trans (map_neg v b))
