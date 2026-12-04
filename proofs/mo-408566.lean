import OMAStatements.S_mo_408566

open OMA.S_mo_408566

namespace OMA.S_mo_408566

lemma product_d_apply {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] {G : Type*} {n : ℕ}
    (f : Co G (∀ i, V i) n) (x : Fin (n + 1) → G) (i : I) :
    d f x i = d (fun t => f t i) x := by
  let e : (∀ j, V j) →+ V i :=
    { toFun := fun v => v i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change e (d f x) = d (fun t => f t i) x
  simp only [d, map_sum, map_zsmul] <;> rfl

lemma product_good_coord {I : Type*} {V : I → Type*}
    [∀ i, TopologicalSpace (V i)] {G : Type*} [Add G] [TopologicalSpace G]
    (A : ∀ i, G → V i → V i) {n : ℕ} {f : Co G (∀ i, V i) n}
    (hf : good (fun g v i => A i g (v i)) f) (i : I) :
    good (A i) (fun x => f x i) := by
  exact ⟨(continuous_apply i).comp hf.1, fun g x => congrFun (hf.2 g x) i⟩

lemma product_good_intro {I : Type*} {V : I → Type*}
    [∀ i, TopologicalSpace (V i)] {G : Type*} [Add G] [TopologicalSpace G]
    (A : ∀ i, G → V i → V i) {n : ℕ} {f : Co G (∀ i, V i) n}
    (hf : ∀ i, good (A i) (fun x => f x i)) :
    good (fun g v i => A i g (v i)) f := by
  refine ⟨continuous_pi (fun i => (hf i).1), ?_⟩
  intro g x
  funext i
  exact (hf i).2 g x

end OMA.S_mo_408566

theorem OMA.solution : type_of% @OMA.S_mo_408566.main := by
  classical
  intro p hp I V hAdd hModule hFinite hTop hDiscrete a ha finite_case n
  let ap (i : I) (g : ℤ_[p]) (v : V i) : V i := a i (.ofAdd g) v
  let az (i : I) (g : ℤ) (v : V i) : V i := ap i (g : ℤ_[p]) v
  change compOK (fun g v i => ap i g (v i)) n
  constructor
  · intro z hz hdz
    have h (i : I) :=
      (finite_case i n).1 (fun x => z x i) (product_good_coord az hz i) (by
        funext x
        rw [← product_d_apply z x i]
        exact congrFun (congrFun hdz x) i)
    choose y hy using h
    choose b hb using (fun i => (hy i).2.2)
    refine ⟨fun x i => y i x, product_good_intro ap (fun i => (hy i).1), ?_,
      fun x i => b i x, product_good_intro az (fun i => (hb i).1), ?_, ?_⟩
    · funext x i
      rw [product_d_apply]
      exact congrFun (hy i).2.1 x
    · intro hn
      funext x i
      exact congrFun ((hb i).2.1 hn) x
    · funext x i
      change z x i - pull (y i) x = d (fun t j => b j t) x i
      rw [product_d_apply]
      exact congrFun (hb i).2.2 x
  · intro y hy hdy hboundary
    obtain ⟨b, hb, hb0, heq⟩ := hboundary
    have h (i : I) :=
      (finite_case i n).2 (fun x => y x i) (product_good_coord ap hy i) (by
        funext x
        rw [← product_d_apply y x i]
        exact congrFun (congrFun hdy x) i) (by
        refine ⟨fun x => b x i, product_good_coord az hb i, ?_, ?_⟩
        · intro hn
          funext x
          exact congrFun (congrFun (hb0 hn) x) i
        · funext x
          rw [← product_d_apply b x i]
          exact congrFun (congrFun heq x) i)
    choose c hc using h
    refine ⟨fun x i => c i x, product_good_intro ap (fun i => (hc i).1), ?_, ?_⟩
    · intro hn
      funext x i
      exact congrFun ((hc i).2.1 hn) x
    · funext x i
      rw [product_d_apply]
      exact congrFun (hc i).2.2 x
