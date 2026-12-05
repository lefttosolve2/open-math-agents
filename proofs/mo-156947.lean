import OMAStatements.S_mo_156947
import Mathlib
open OMA.S_mo_156947
private theorem plen {α β : Type} (l : List α) (k : List β) : (l.product k).length = l.length*k.length := by
  induction l with
  | nil => simp [List.product]
  | cons a l ih => simp [List.product, Nat.add_mul, Nat.add_comm]
private theorem calls {α : Type} (f : α → Bool) (l : List α) : (run f l).2 = l.length := by induction l with | nil => rfl | cons a l ih => simp [run, ih]
private theorem accepts {α : Type} (f : α → Bool) (l : List α) : (run f l).1 = true ↔ ∀ a ∈ l, f a = true := by induction l with | nil => simp [run] | cons a l ih => simp [run, ih]
private theorem full (n) (i : Op n) : i ∈ program n := by rcases i with a | a | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [program]
private theorem verified {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) : (verify G C).1 = true ↔ ∀ i, localTest G C.2.2 C.1 C.2.1 i = true := by simp [verify, accepts, full]
private theorem cayley_of_table {V : Type} (G : SimpleGraph V) (m : V → V → V) (e : V) (inv : V → V)
    (he : ∀ a, m e a = a ∧ m a e = a) (hi : ∀ a, m (inv a) a = e) (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (hAdj : ∀ a b c, G.Adj (m a b) (m a c) ↔ G.Adj b c) : IsCayley G := by
  let g : Group V := { mul := m, one := e, inv := inv, div := fun a b => m a (inv b), div_eq_mul_inv := fun _ _ => rfl, mul_assoc := ha, one_mul := fun a => (he a).1, mul_one := fun a => (he a).2, inv_mul_cancel := hi }
  letI := g
  have h' (a b c : V) : G.Adj (a*b) (a*c) ↔ G.Adj b c := hAdj a b c
  refine ⟨V, g, Equiv.refl _, {a | G.Adj 1 a}, ?_⟩
  change ¬ G.Adj 1 1 ∧ (∀ a : V, G.Adj 1 a ↔ G.Adj 1 a⁻¹) ∧ _
  refine ⟨by simp, ?_, ?_⟩
  · intro a
    have hh := h' a⁻¹ 1 a
    rw [mul_one, inv_mul_cancel] at hh
    exact hh.symm.trans (G.adj_comm _ _)
  · intro x y
    change G.Adj x y ↔ G.Adj 1 (x⁻¹ * y)
    have hh := h' x⁻¹ x y
    rw [inv_mul_cancel] at hh
    exact hh.symm
theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  constructor
  · intro n G ask hok
    cases n with
    | zero => simp [vtAlg]
    | succ n =>
      refine ⟨by simp [vtAlg,calls], ?_⟩
      simp only [vtAlg, accepts, List.mem_finRange, forall_const, hok]
      constructor
      · intro h
        have h₀ (v : Fin (n+1)) : RootIso G 0 v := by
          refine Fin.cases ?_ (fun i => h i) v
          exact ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }, rfl⟩
        intro v w
        obtain ⟨f, hf⟩ := h₀ v
        obtain ⟨g, hg⟩ := h₀ w
        refine ⟨f.symm.trans g, ?_⟩
        change g (f.symm v) = w
        rw [← hf, f.symm_apply_apply, hg]
      · intro h i
        exact h 0 i.succ
  · intro n G _
    constructor
    · intro C
      constructor <;> simp [words, verify, program, calls, plen] <;> ring
    · simp_rw [verified]
      constructor
      · rintro ⟨K, g, f, S, h⟩
        letI := g
        obtain ⟨_, _, hAdj⟩ := h
        let e := f.symm (1 : K)
        let inv := fun a => f.symm ((f a)⁻¹)
        let m := fun a b => f.symm (f a * f b)
        have he : f e = 1 := f.apply_symm_apply _
        have hi (a) : f (inv a) = (f a)⁻¹ := f.apply_symm_apply _
        have hm (a b) : f (m a b) = f a * f b := f.apply_symm_apply _
        refine ⟨⟨e, inv, m⟩, ?_⟩
        rintro (a | a | ⟨a,b,c⟩ | ⟨a,b,c⟩) <;> simp only [localTest, decide_eq_true_eq]
        · constructor <;> apply f.injective <;> simp [hm, he]
        · constructor <;> apply f.injective <;> simp [hm, hi, he]
        · apply f.injective
          simp [hm, mul_assoc]
        · rw [hAdj, hAdj, hm, hm]
          simp [mul_assoc]
      · rintro ⟨⟨e, inv, m⟩, h⟩
        apply cayley_of_table G m e inv
        · intro a
          exact of_decide_eq_true (h (.inl a))
        · intro a
          exact (of_decide_eq_true (h (.inr (.inl a))) : m (inv a) a = e ∧ m a (inv a) = e).1
        · intro a b c
          exact of_decide_eq_true (h (.inr (.inr (.inl (a,b,c)))))
        · intro a b c
          exact of_decide_eq_true (h (.inr (.inr (.inr (a,b,c)))))
