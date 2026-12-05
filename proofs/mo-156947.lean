import OMAStatements.S_mo_156947
import Mathlib

namespace OMA.S_mo_156947

private lemma run_snd {α : Type} (test : α → Bool) :
    ∀ l : List α, (run test l).2 = l.length
  | [] => rfl
  | _ :: t => by
      simp only [run, List.length_cons]
      rw [run_snd test t]

private lemma run_fst {α : Type} (test : α → Bool) :
    ∀ l : List α, (run test l).1 = true ↔ ∀ a ∈ l, test a = true
  | [] => by simp [run]
  | a :: t => by
      simp only [run, Bool.and_eq_true, run_fst test t, List.mem_cons, forall_eq_or_imp]

private lemma part1 (n : ℕ) (G : SimpleGraph (Fin n)) (ask : Fin n → Fin n → Bool)
    (hask : ∀ v w, ask v w = true ↔ RootIso G v w) :
    (vtAlg ask).2 = n - 1 ∧ ((vtAlg ask).1 = true ↔ ∀ v w, RootIso G v w) := by
  cases n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [vtAlg, true_iff]
    intro v
    exact Fin.elim0 v
  | succ k =>
    refine ⟨?_, ?_⟩
    · simp only [vtAlg, run_snd, List.length_finRange, Nat.add_sub_cancel]
    · simp only [vtAlg, run_fst, List.mem_finRange, true_imp_iff, hask]
      constructor
      · intro h v w
        have h0 : ∀ u : Fin (k + 1), RootIso G 0 u := by
          intro u
          refine Fin.cases ?_ ?_ u
          · exact ⟨SimpleGraph.Iso.refl, rfl⟩
          · intro i
            exact h i
        obtain ⟨fv, hfv⟩ := h0 v
        obtain ⟨fw, hfw⟩ := h0 w
        refine ⟨fv.symm.trans fw, ?_⟩
        change fw (fv.symm v) = w
        rw [fv.symm_apply_eq.mpr hfv.symm, hfw]
      · intro h i
        exact h 0 i.succ

private lemma mem_list_product {α β : Type*} {l1 : List α} {l2 : List β} {p : α × β} :
    p ∈ l1.product l2 ↔ p.1 ∈ l1 ∧ p.2 ∈ l2 := by
  rcases p with ⟨a, b⟩
  simp [List.product]

private lemma verify_fst_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) :
    (verify G C).1 = true ↔
      (∀ a, C.2.2 C.1 a = a ∧ C.2.2 a C.1 = a) ∧
      (∀ a, C.2.2 (C.2.1 a) a = C.1 ∧ C.2.2 a (C.2.1 a) = C.1) ∧
      (∀ a b c, C.2.2 (C.2.2 a b) c = C.2.2 a (C.2.2 b c)) ∧
      (∀ a b c, G.Adj (C.2.2 a b) (C.2.2 a c) ↔ G.Adj b c) := by
  rcases C with ⟨e, inv, m⟩
  simp only [verify, run_fst, program, List.mem_append, List.mem_map, mem_list_product,
    List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      have ha := h (.inl a) (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
      simpa [localTest] using ha
    · intro a
      have ha := h (.inr (.inl a)) (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
      simpa [localTest] using ha
    · intro a b c
      have habc := h (.inr (.inr (.inl (a, b, c)))) (Or.inl (Or.inr ⟨(a, b, c), rfl⟩))
      simpa [localTest] using habc
    · intro a b c
      have habc := h (.inr (.inr (.inr (a, b, c)))) (Or.inr ⟨(a, b, c), rfl⟩)
      simpa [localTest] using habc
  · rintro ⟨h1, h2, h3, h4⟩ op hop
    rcases hop with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨⟨a, b, c⟩, rfl⟩) | ⟨⟨a, b, c⟩, rfl⟩
    · simpa [localTest] using h1 a
    · simpa [localTest] using h2 a
    · simpa [localTest] using h3 a b c
    · simpa [localTest] using h4 a b c

private lemma length_list_product {α β : Type*} (l1 : List α) (l2 : List β) :
    (l1.product l2).length = l1.length * l2.length := by
  simp only [List.product]
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

private lemma part2 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ C : Cert n, (words C).length = 1 + n + n * n ∧ (verify G C).2 = 2 * n + 2 * n ^ 3) ∧
    (IsCayley G ↔ ∃ C : Cert n, (verify G C).1 = true) := by
  refine ⟨?_, ?_⟩
  · intro C
    refine ⟨?_, ?_⟩
    · simp only [words, List.length_cons, List.length_append, List.length_ofFn, List.length_map,
        length_list_product, List.length_finRange]
      ring
    · simp only [verify, run_snd, program, List.length_append, List.length_map,
        length_list_product, List.length_finRange]
      ring
  · constructor
    · rintro ⟨K, g, f, S, h1, hsym, hadj⟩
      let _ := g
      let e : Fin n := f.symm 1
      let inv : Fin n → Fin n := fun a => f.symm ((f a)⁻¹)
      let m : Fin n → Fin n → Fin n := fun a b => f.symm (f a * f b)
      refine ⟨(e, inv, m), (verify_fst_iff G (e, inv, m)).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro a
        simp [e, m]
      · intro a
        simp [e, inv, m]
      · intro a b c
        simp [m, mul_assoc]
      · intro a b c
        rw [hadj, hadj]
        simp only [m, Equiv.apply_symm_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · rintro ⟨⟨e, inv, m⟩, hok⟩
      obtain ⟨h1, h2, h3, h4⟩ := (verify_fst_iff G (e, inv, m)).mp hok
      let _ : Mul (Fin n) := ⟨m⟩
      let _ : One (Fin n) := ⟨e⟩
      let _ : Inv (Fin n) := ⟨inv⟩
      let g : Group (Fin n) :=
        Group.ofLeftAxioms h3 (fun a => (h1 a).1) (fun a => (h2 a).1)
      refine ⟨Fin n, g, Equiv.refl (Fin n), {a : Fin n | G.Adj e a}, ?_, ?_, ?_⟩
      · change ¬ G.Adj e e
        exact G.loopless.irrefl e
      · intro a
        change G.Adj e a ↔ G.Adj e (inv a)
        have hstep := h4 (inv a) e a
        rw [(h1 (inv a)).2, (h2 a).1] at hstep
        rw [← hstep, G.adj_comm]
      · intro x y
        change G.Adj x y ↔ G.Adj e (m (inv x) y)
        have hstep := h4 (inv x) x y
        rw [(h2 x).1] at hstep
        exact hstep.symm

end OMA.S_mo_156947

theorem OMA.solution : type_of% @OMA.S_mo_156947.main :=
  ⟨OMA.S_mo_156947.part1, fun n G _ => OMA.S_mo_156947.part2 n G⟩
