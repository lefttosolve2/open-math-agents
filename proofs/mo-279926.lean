import OMAStatements.S_mo_279926
import Mathlib

open OMA.S_mo_279926

namespace OMA.H279926

def rv {k : ℕ} (w : Walk k) : Coord k → ZMod 2 := fun j => ((row w j : ℤ) : ZMod 2)
def pv {k : ℕ} (a : Arc k) : Coord k → ZMod 2 := fun j => ((powers a j : ℤ) : ZMod 2)

lemma rv_nil {k : ℕ} : rv ([] : Walk k) = 0 := by
  funext j; simp [rv, row]

lemma rv_cons {k : ℕ} (a : Arc k) (s : Bool) (w : Walk k) :
    rv ((a, s) :: w) = pv a + rv w := by
  funext j
  cases s <;> simp [rv, pv, row, ZMod.neg_eq_self_mod_two]

lemma lift_eq {k : ℕ} (f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2) (t : Arc k → ZMod 2)
    (ht : ∀ a, t a = f (pv a)) (w : Walk k) : ∀ b, liftSheet t w b = b + f (rv w) := by
  induction w with
  | nil => intro b; simp [liftSheet, rv_nil]
  | cons x w ih =>
    intro b
    obtain ⟨a, s⟩ := x
    simp only [liftSheet, rv_cons, map_add, ih, ht, add_assoc]

lemma rv_triangle {k : ℕ} (i : Fin k) : rv (triangle i) = 0 := by
  funext j
  simp [rv, triangle, around, row, powers]

end OMA.H279926

open OMA.H279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  intro k edges m
  constructor
  · rintro ⟨n, hn⟩ t ⟨htri, hedge⟩ b
    let c : Coord k → ZMod 2 := fun j => if j.2 then t (j.1, .doublePrime) else t (j.1, .z)
    let f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ j, c j • LinearMap.proj j
    have hf : ∀ v, f v = ∑ j, c j * v j := by intro v; simp [f]
    have hsingle : ∀ j0 : Coord k, f (Pi.single j0 1) = c j0 := by
      intro j0; rw [hf]; simp [Pi.single_apply]
    have ht : ∀ a, t a = f (pv a) := by
      rintro ⟨i, s⟩
      cases s with
      | z =>
        have : pv (i, Shape.z) = Pi.single (i,false) 1 := by
          funext j; simp [pv, powers, Pi.single_apply]
        rw [this, hsingle]; rfl
      | prime =>
        have : pv (i, Shape.prime) = Pi.single (i,false) 1 + Pi.single (i,true) 1 := by
          funext j; simp [pv, powers, Pi.single_apply]; split_ifs <;> simp_all <;> decide
        rw [this, map_add, hsingle, hsingle]
        have h0 := htri i 0
        simp [triangle, around, liftSheet] at h0
        simp only [c]
        simp only [ite_true, ite_false, Bool.false_eq_true]
        revert h0
        generalize t (i, Shape.z) = x
        generalize t (i, Shape.prime) = y
        generalize t (i, Shape.doublePrime) = z
        revert x y z
        decide
      | doublePrime =>
        have : pv (i, Shape.doublePrime) = Pi.single (i,true) 1 := by
          funext j; simp [pv, powers, Pi.single_apply]
        rw [this, hsingle]; rfl
    have key := lift_eq f t ht
    rw [key]
    have hE : ∀ i, f (rv (around (edges i))) = 0 := by
      intro i; have := hedge i 0; rw [key] at this; simpa using this
    have hsum : rv m + ∑ i, (n i : ZMod 2) • rv (around (edges i)) = 0 := by
      funext j
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hn j)
      simpa [rv, Finset.sum_apply] using this
    have := congrArg f hsum
    simp [map_sum, hE] at this
    simp [this]
  · intro H
    by_contra hna
    have hnot : rv m ∉ Submodule.span (ZMod 2) (Set.range fun i => rv (around (edges i))) := by
      intro hm
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hm
      apply hna
      refine ⟨fun i => ((c i).val : ℤ), fun j => ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      have hj := congrFun hc j
      simp [Finset.sum_apply, rv] at hj
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rw [hj]
      generalize ((row m j : ℤ) : ZMod 2) = x
      revert x; decide
    obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let t : Arc k → ZMod 2 := fun a => f (pv a)
    have key := lift_eq f t (fun a => rfl)
    have hc : coversLink edges t := by
      refine ⟨fun i b => ?_, fun i b => ?_⟩
      · rw [key, rv_triangle]; simp
      · rw [key]
        have hmem : rv (around (edges i)) ∈ Submodule.span (ZMod 2) (Set.range fun i => rv (around (edges i))) :=
          Submodule.subset_span ⟨i, rfl⟩
        have : f (rv (around (edges i))) ∈ (Submodule.span (ZMod 2) (Set.range fun i => rv (around (edges i)))).map f :=
          Submodule.mem_map_of_mem hmem
        rw [h2] at this
        simp at this
        simp [this]
    have := H t hc 0
    rw [key] at this
    simp at this
    exact h1 this
