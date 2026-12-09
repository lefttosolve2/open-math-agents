import OMAStatements.S_mo_481348

namespace OMA.P481348

open OMA.S_mo_481348

def ok (a b : Fin 4) : Prop := b = 0 ∨ (b = 1 ∧ a.val ≤ 1)

def X0 : Set (ℕ → Fin 4) := {x | ∀ i, ok (x i) (x (i + 1))}

theorem X0_sft : IsSFT X0 := ⟨2, {w | ¬ ok (w 0) (w 1)}, by ext; simp [X0]⟩

theorem iter_shift {α : Type} (n : ℕ) (x : ℕ → α) : shift^[n] x = fun k => x (k + n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp only [shift]
    rw [show k + 1 + m = k + (m + 1) by omega]

theorem per_small {x : ℕ → Fin 4} {n : ℕ} (hn : 1 ≤ n) (hX : x ∈ X0)
    (hx : ∀ k, x (k + n) = x k) (k : ℕ) : (x k).val ≤ 1 := by
  rw [← hx k, show k + n = k + n - 1 + 1 by omega]
  rcases hX (k + n - 1) with h | ⟨h, _⟩ <;> rw [h] <;> decide

def perEquiv (n : ℕ) (hn : 1 ≤ n) :
    {x : ℕ → Fin 4 // x ∈ X0 ∧ ∀ k, x (k + n) = x k} ≃ (Fin n → Fin 2) where
  toFun x := fun i => ⟨(x.1 i).val, by have := per_small hn x.2.1 x.2.2 i; omega⟩
  invFun w := ⟨fun k => ⟨w ⟨k % n, Nat.mod_lt _ (by omega)⟩, by omega⟩,
    fun i => by simp only [ok, Fin.ext_iff]; omega, fun k => Fin.ext (by simp)⟩
  left_inv x := Subtype.ext (funext fun k => Fin.ext (congrArg Fin.val (Function.Periodic.map_mod_nat x.2.2 k)))
  right_inv w := funext fun i => Fin.ext (by simp [Nat.mod_eq_of_lt i.2])

theorem X0_count (n : ℕ) (hn : 1 ≤ n) : {x ∈ X0 | shift^[n] x = x}.ncard = 2 ^ n := by
  have : {x ∈ X0 | shift^[n] x = x} = {x | x ∈ X0 ∧ ∀ k, x (k + n) = x k} := by
    ext
    simp [iter_shift, funext_iff]
  rw [this, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (perEquiv n hn)).trans (by simp)

def pre (c : Fin 4) : ℕ → Fin 4 := fun k => if k = 0 then c else 0

end OMA.P481348

open OMA.S_mo_481348 OMA.P481348 in
theorem OMA.solution : type_of% @OMA.S_mo_481348.main := by
  intro H
  obtain ⟨h, hh⟩ := H X0 X0_sft X0_count
  let z : X0 := ⟨fun _ => 0, fun _ => Or.inl rfl⟩
  let y : Fin 4 → X0 := fun c => ⟨pre c, fun _ => Or.inl (by simp [pre])⟩
  have hy (c) : h z = shift (h (y c)) := hh (y c) z (funext fun _ => by simp [shift, pre, z, y])
  obtain ⟨c, d, hcd, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun c => h (y c) 0)
    (by simp)
  apply hcd
  have hyy : h (y c) = h (y d) := funext fun k => by
    cases k
    · exact heq
    · simpa [shift] using (congrFun (hy c) _).symm.trans (congrFun (hy d) _)
  simpa [y, pre] using congrArg (fun u : X0 => (u : ℕ → Fin 4) 0) (h.injective hyy)
