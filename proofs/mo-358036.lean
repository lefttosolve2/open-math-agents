import OMAStatements.S_mo_358036

open OMA.S_mo_358036

variable {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M]

lemma mo358036_succ (D : Data k A M) (a : A) (hmc : D.dA a + a * a = 0)
    (q : ℤ) (f : Cochains k A M) (n : ℕ) :
    coboundary D q f (n + 1) (fun _ => 1) (fun _ => a) =
      D.dM (f (n + 1) (fun _ => a)) -
        sign k q • internal D f (n + 1) (fun _ => 1) (fun _ => a) +
        sign k q • internal D f n (fun _ => 1) (fun _ => a) +
        D.l a (f n (fun _ => a)) - sign k q • D.r (f n (fun _ => a)) a := by
  have hm : -D.dA a = a * a := calc
    -D.dA a = -D.dA a + (D.dA a + a * a) := by rw [hmc, add_zero]
    _ = a * a := by abel
  have hs0 : sign k 0 = 1 := by norm_num [sign, Int.even_iff]
  have hs1 : sign k 1 = -1 := by norm_num [sign, Int.even_iff]
  have hadj : adjacent f n (fun _ => 1) (fun _ => a) =
      -internal D f n (fun _ => 1) (fun _ => a) := by
    simp only [internal, adjacent, before, sub_self, Finset.sum_const_zero, zero_add,
      hm, ite_self, hs0, hs1, one_smul, neg_one_smul, Finset.sum_neg_distrib]
  simp only [coboundary, hadj, sub_self, Finset.sum_const_zero, mul_zero, add_zero,
    hs0, one_smul, smul_neg, sub_neg_eq_add]

lemma mo358036_sum (D : Data k A M) (a : A) (hmc : D.dA a + a * a = 0)
    (q : ℤ) (f : Cochains k A M) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), coboundary D q f n (fun _ => 1) (fun _ => a)) =
      D.dM (f N (fun _ => a)) -
        sign k q • internal D f N (fun _ => 1) (fun _ => a) +
        twisted D a q (∑ n ∈ Finset.range N, f n (fun _ => a)) := by
  induction N with
  | zero =>
    simp [coboundary, internal, twisted]
  | succ N ih =>
    calc
      _ = (∑ n ∈ Finset.range (N + 1),
          coboundary D q f n (fun _ => 1) (fun _ => a)) +
          coboundary D q f (N + 1) (fun _ => 1) (fun _ => a) :=
        Finset.sum_range_succ _ _
      _ = _ := by
        rw [ih, mo358036_succ D a hmc, Finset.sum_range_succ]
        simp only [twisted, map_add, LinearMap.add_apply, smul_add]
        abel

theorem OMA.solution : type_of% @OMA.S_mo_358036.main := by
  intro k A M _ _ _ _ _ D a ha hmc q f hf N hN
  have hsum :
      (∑ n ∈ Finset.range (N + 1), coboundary D q f n (fun _ => 1) (fun _ => a)) =
        twisted D a q (∑ n ∈ Finset.range N, f n (fun _ => a)) := by
    simpa [hN N le_rfl, internal] using mo358036_sum D a hmc q f N
  refine ⟨?_, hsum, ?_⟩
  · apply Submodule.sum_mem
    intro n hn
    simpa using hf n (fun _ => (1 : ℤ)) (fun _ => a) (fun _ => ha)
  · intro hc
    rw [← hsum]
    exact Finset.sum_eq_zero (fun n _ => hc n _ _ (fun _ => ha))
