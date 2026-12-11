import OMAStatements.S_mo_469151
import Mathlib

open OMA.S_mo_469151

private def idOE (k : ℕ) : Inj k k := RelEmbedding.refl (· ≤ ·)

private def vertex {n : ℕ} (b : Fin (n+1)) : Inj 0 n :=
  OrderEmbedding.ofStrictMono (fun _ => b) (by intro i j h; omega)

private theorem slide_comp {m n : ℕ} {p q : Pairs m n} (h : Slide m n p q) :
    composite p = composite q := by
  cases h
  apply RelEmbedding.ext
  intro x
  rfl

private def collapse (m n : ℕ) : Coend m n → Inj m n :=
  Quot.lift composite (fun _ _ h => slide_comp h)

private theorem dim_le {m n : ℕ} (f : Inj m n) : m ≤ n := by
  have hh := Fintype.card_le_of_injective f f.toEmbedding.injective
  simp only [Fintype.card_fin] at hh
  omega

private def equiv (m n : ℕ) : Coend m n ≃ Inj m n where
  toFun := collapse m n
  invFun f := Quot.mk _ ⟨⟨m, le_rfl, dim_le f⟩, f, idOE m⟩
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨c, g, f⟩ := p
      exact Quot.sound (Slide.move ⟨m, le_rfl, le_trans c.property.1 c.property.2⟩ c (idOE m) f g)
  right_inv := by tauto

private def three : Fin 3 → Pairs 0 1 := ![
  ⟨⟨0, by decide⟩, vertex 0, idOE 0⟩,
  ⟨⟨0, by decide⟩, vertex 1, idOE 0⟩,
  ⟨⟨1, by decide⟩, idOE 1, vertex 0⟩]

private theorem three_inj : Function.Injective three := by decide

private def bit (f : Faces 0 1) : Bool := (f.val 0).getD false

private theorem bit_inj : Function.Injective bit := by decide

private def twoBits (b : Fin 2 → Bool) : Faces 0 2 :=
  ⟨fun i => some (b i), by simp⟩

private theorem twoBits_inj : Function.Injective twoBits := by decide

private theorem eval_inj : Function.Injective (fun f : Inj 0 2 => f 0) := by
  intro f g h
  apply RelEmbedding.ext
  intro i
  have hi : i = 0 := by omega
  simpa [hi] using h

theorem OMA.solution : type_of% @OMA.S_mo_469151.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨equiv, ?_, ?_⟩
    · intro m n p
      rfl
    · let id : ∀ m, Coend m m := fun m => (equiv m m).symm (idOE m)
      let comp : ∀ {l m n}, Coend l m → Coend m n → Coend l n :=
        fun {l m n} f g => (equiv l n).symm ((equiv l m f).trans (equiv m n g))
      have hi (m : ℕ) : equiv m m (id m) = idOE m := (equiv m m).apply_symm_apply _
      have hc {l m n} (f : Coend l m) (g : Coend m n) :
          equiv l n (comp f g) = (equiv l m f).trans (equiv m n g) :=
        (equiv l n).apply_symm_apply _
      refine ⟨id, @comp, hi, fun _ _ _ => hc, ?_, ?_⟩
      · intro m n f
        constructor <;> apply (equiv m n).injective <;> rw [hc, hi] <;>
          apply RelEmbedding.ext <;> intro i <;> rfl
      · tauto
  · intro hall
    obtain ⟨e⟩ := hall 0 1 (by decide)
    have h := Fintype.card_le_of_injective _ (bit_inj.comp (e.injective.comp three_inj))
    simp at h
  · intro hall
    obtain ⟨e⟩ := hall 0 2 (by decide)
    have h := Fintype.card_le_of_injective _
      (eval_inj.comp ((equiv 0 2).injective.comp (e.symm.injective.comp twoBits_inj)))
    simp at h
