import OMAStatements.S_mo_380203

open OMA.S_mo_380203

private def eword {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | j :: t => (e j).comp (eword e t)

private lemma eword_apply {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : I → V →ₗ[K] V) (p : List I) (x : V) :
    eword e p x = word e x p := by
  induction p with
  | nil => rfl
  | cons j t ih =>
      change e j (eword e t x) = e j (word e x t)
      rw [ih]

private lemma eword_append_apply {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : I → V →ₗ[K] V) (p q : List I) (x : V) :
    eword e (p ++ q) x = eword e p (eword e q x) := by
  induction p with
  | nil => rfl
  | cons j t ih =>
      change e j (eword e (t ++ q) x) = e j (eword e t (eword e q x))
      rw [ih]

private lemma eq_nil_of_count_zero {I : Type*} [DecidableEq I]
    (q : List I) (h : ∀ a, q.count a = 0) : q = [] := by
  cases q with
  | nil => rfl
  | cons j t =>
      have hzero : (j :: t).count j = 0 := h j
      have hnot : j ∉ (j :: t) := List.count_eq_zero.mp hzero
      exact (hnot (by simp)).elim

private lemma count_shift {I : Type*} [DecidableEq I]
    (u s : List I) (j a : I) :
    (u ++ (j :: s)).count a = ((j :: u) ++ s).count a := by
  simp only [List.count_append, List.count_cons]
  split_ifs <;> omega

private lemma count_cancel {I : Type*} [DecidableEq I]
    (u t r : List I) (i a : I)
    (h : (u ++ (i :: t)).count a = (i :: r).count a) :
    (u ++ t).count a = r.count a := by
  simp only [List.count_append, List.count_cons] at h ⊢
  split_ifs at h ⊢ <;> omega

private lemma h_word {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : I → I → K) (lam : I → K)
    (f h : I → V →ₗ[K] V) (v : V)
    (hh : ∀ i, h i v = lam i • v)
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x)
    (i : I) (t : List I) :
    h i (word f v t) = wt A lam i t • word f v t := by
  induction t with
  | nil =>
      simpa [word, wt] using hh i
  | cons j t ih =>
      calc
        h i (word f v (j :: t)) = h i (f j (word f v t)) := rfl
        _ = f j (h i (word f v t)) - A i j • f j (word f v t) :=
          hhf i j (word f v t)
        _ = f j (wt A lam i t • word f v t) - A i j • f j (word f v t) := by
          rw [ih]
        _ = wt A lam i t • f j (word f v t) - A i j • f j (word f v t) := by
          rw [map_smul]
        _ = (wt A lam i t - A i j) • f j (word f v t) := by
          rw [sub_smul]
        _ = wt A lam i (j :: t) • word f v (j :: t) := rfl

private lemma e_contraction {I K V : Type*} [DecidableEq I] [Field K]
    [AddCommGroup V] [Module K V]
    (A : I → I → K) (lam : I → K)
    (e f h : I → V →ₗ[K] V) (v : V)
    (he : ∀ i, e i v = 0)
    (hh : ∀ i, h i v = lam i • v)
    (hef : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x)
    (i : I) (r : List I) :
    ∀ (q : List I) (T : V →ₗ[K] V) (u : List I) (k : List I → K),
      (∀ s, (∀ a, (u ++ s).count a = r.count a) →
        T (word f v s) = k s • v) →
      (∀ a, (u ++ q).count a = (i :: r).count a) →
      T (e i (word f v q)) = contract A lam i k q • v := by
  intro q
  induction q with
  | nil =>
      intro T u k _ _
      simp [word, he, contract]
  | cons j t ih =>
      intro T u k hT hcnt
      have hfirst : T (f j (e i (word f v t))) =
          contract A lam i (fun s => k (j :: s)) t • v := by
        change (T.comp (f j)) (e i (word f v t)) = _
        apply ih (T.comp (f j)) (j :: u) (fun s => k (j :: s))
        · intro s hs
          change T (word f v (j :: s)) = k (j :: s) • v
          apply hT
          intro a
          exact (count_shift u s j a).trans (hs a)
        · intro a
          exact (count_shift u t j a).symm.trans (hcnt a)
      have hsecond :
          T (if i = j then h i (word f v t) else 0) =
            (if i = j then wt A lam i t * k t else 0) • v := by
        split_ifs with hij
        · subst j
          have hcount : ∀ a, (u ++ t).count a = r.count a := by
            intro a
            exact count_cancel u t r i a (hcnt a)
          rw [h_word A lam f h v hh hhf i t]
          rw [map_smul, hT t hcount, smul_smul]
        · simp
      calc
        T (e i (word f v (j :: t))) =
            T (f j (e i (word f v t)) +
              (if i = j then h i (word f v t) else 0)) := by
          rw [show word f v (j :: t) = f j (word f v t) from rfl,
            hef i j (word f v t)]
        _ = T (f j (e i (word f v t))) +
            T (if i = j then h i (word f v t) else 0) := by
          rw [map_add]
        _ = contract A lam i (fun s => k (j :: s)) t • v +
            (if i = j then wt A lam i t * k t else 0) • v := by
          rw [hfirst, hsecond]
        _ = contract A lam i k (j :: t) • v := by
          simp only [contract, add_smul]

private lemma coeff_word {I K V : Type*} [DecidableEq I] [Field K]
    [AddCommGroup V] [Module K V]
    (A : I → I → K) (lam : I → K)
    (e f h : I → V →ₗ[K] V) (v : V)
    (he : ∀ i, e i v = 0)
    (hh : ∀ i, h i v = lam i • v)
    (hef : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) :
    ∀ (r q : List I), (∀ a, r.reverse.count a = q.count a) →
      word e (word f v q) r.reverse = coeff A lam r q • v := by
  intro r
  induction r with
  | nil =>
      intro q hcnt
      have hq : q = [] := by
        apply eq_nil_of_count_zero
        intro a
        simpa using (hcnt a).symm
      subst q
      simp [word, coeff]
  | cons i r ih =>
      intro q hcnt
      calc
        word e (word f v q) (i :: r).reverse =
            eword e (r.reverse ++ [i]) (word f v q) := by
          rw [List.reverse_cons, eword_apply]
        _ = eword e r.reverse (e i (word f v q)) := by
          rw [eword_append_apply]
          rfl
        _ = contract A lam i (coeff A lam r) q • v := by
          apply e_contraction A lam e f h v he hh hef hhf i r q
            (eword e r.reverse) [] (coeff A lam r)
          · intro s hs
            rw [eword_apply]
            apply ih
            intro a
            rw [List.count_reverse]
            simpa using (hs a).symm
          · intro a
            have hrev : (i :: r).reverse.count a = (i :: r).count a := by
              rw [List.count_reverse]
            exact (hcnt a).symm.trans hrev
        _ = coeff A lam (i :: r) q • v := rfl

theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro I K V _ _ _ _ A lam e f h v he hh hef hhf p q hpq
  have hres := coeff_word A lam e f h v he hh hef hhf p.reverse q (by
    intro a
    simpa using hpq a)
  simpa using hres
