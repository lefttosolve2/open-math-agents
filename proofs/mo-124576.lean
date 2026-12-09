import OMAStatements.S_mo_124576

namespace OMA.S_mo_124576

variable {M : Type} {R : M → M → Prop}

lemma oma_sat_ren (p : Form) (v : ℕ → M) (f : ℕ → ℕ) :
    sat R v (ren f p) ↔ sat R (v ∘ f) p := by
  induction p generalizing v f with
  | bot => rfl
  | eqv => rfl
  | mem => rfl
  | imp p q hp hq => simp only [ren, sat, hp, hq]
  | all p hp =>
    simp only [ren, sat, hp]
    have he (a : M) : (push a v ∘ push 0 (fun n => f n + 1)) = push a (v ∘ f) := by
      funext n
      cases n <;> rfl
    simp only [he]

lemma oma_inst_env (v : ℕ → M) (i : ℕ) : v ∘ push i id = push (v i) v := by
  funext n
  cases n <;> rfl

lemma oma_logical (p : Form) (h : logical p) (v : ℕ → M) : sat R v p := by
  cases h with
  | k => exact fun hp _ => hp
  | s => exact fun h₁ h₂ hp => h₁ hp (h₂ hp)
  | classicalD =>
    classical
    exact not_not.mp
  | allImp => exact fun h₁ h₂ a => h₁ a (h₂ a)
  | gen p =>
    intro hp a
    apply (oma_sat_ren _ _ _).mpr
    exact hp
  | inst p i =>
    intro hp
    simpa only [instanceAt, oma_sat_ren, oma_inst_env] using hp (v i)
  | refl => rfl
  | subst p i j =>
    change v i = v j → sat R v (instanceAt i p) → sat R v (instanceAt j p)
    simp only [instanceAt, oma_sat_ren, oma_inst_env]
    intro h hp
    rwa [← h]

lemma oma_trace (H : ZF R) (ps : List Form) (h : traceOK ps) :
    ∀ p ∈ ps, ∀ v, sat R v p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases h with ⟨ht, ha⟩
    have hs := ih ht
    intro q hq
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      rcases ha with ha | ha | ⟨q, hmem, hi⟩ | ⟨q, hmem, he⟩
      · exact H p ha
      · exact oma_logical p ha
      · intro v
        exact hs _ hi v (hs _ hmem v)
      · subst p
        exact fun v a => hs q hmem (push a v)
    · exact hs q hm

lemma oma_no_refutation (H : ZF R) (v : ℕ → M) (n : ℕ) : ¬refutation n := by
  rintro ⟨ps, hp, _⟩
  exact oma_trace H _ hp _ (List.mem_cons_self ..) v

lemma oma_sat_conj (v : ℕ → M) (p q : Form) :
    sat R v (conj p q) ↔ sat R v p ∧ sat R v q := by
  classical
  change ¬ (sat R v p → ¬ sat R v q) ↔ _
  tauto

lemma oma_sat_disj (v : ℕ → M) (p q : Form) :
    sat R v (disj p q) ↔ sat R v p ∨ sat R v q := by
  classical
  change (¬ sat R v p → sat R v q) ↔ _
  tauto

lemma oma_sat_equiv (v : ℕ → M) (p q : Form) :
    sat R v (equivF p q) ↔ (sat R v p ↔ sat R v q) := by
  rw [equivF, oma_sat_conj]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

lemma oma_sat_ex (v : ℕ → M) (p : Form) :
    sat R v (ex p) ↔ ∃ x, sat R (push x v) p := by
  classical
  change (¬ ∀ x, ¬ sat R (push x v) p) ↔ _
  simp only [not_forall, not_not]

lemma oma_separate (H : ZF R) (p : Form) (a : M) (v : ℕ → M) :
    ∃ b, ∀ x, R x b ↔ R x a ∧ sat R (push x v) p := by
  have h := H (sepF p) (Or.inr (Or.inl ⟨p, rfl⟩)) v
  simp only [sepF, sat, oma_sat_ex, oma_sat_equiv, oma_sat_conj, oma_sat_ren, push] at h
  obtain ⟨b, hb⟩ := h a
  refine ⟨b, fun x => ?_⟩
  have he : (push x (push b (push a v)) ∘ push 0 (fun n => n+3)) = push x v := by
    funext n
    cases n <;> rfl
  simpa only [he] using hb x

lemma oma_induction (H : ZF R) (O : Omega R) (p : Form) (v : ℕ → M)
    (hz : sat R (push O.z v) p)
    (hs : ∀ x, R x O.ω → sat R (push x v) p → sat R (push (O.s x) v) p) :
    ∀ x, R x O.ω → sat R (push x v) p := by
  obtain ⟨b, hb⟩ := oma_separate H p O.ω v
  have h₀ : R O.z b := (hb _).mpr ⟨O.zero_nat, hz⟩
  have hₛ (x : M) (hx : R x b) : R (O.s x) b := by
    obtain ⟨hw, hp⟩ := (hb x).mp hx
    exact (hb _).mpr ⟨O.succ_nat x hw, hs x hw hp⟩
  exact fun x hx => ((hb x).mp (O.least b h₀ hₛ x hx)).2

lemma oma_singleton (H : ZF R) (x : M) : ∃ a, ∀ y, R y a ↔ y = x := by
  let p : Form := .all (.all (ex (.all (equivF (.mem 0 1) (disj (.eqv 0 3) (.eqv 0 2))))))
  have h := H p (Or.inl (by simp [p, fixed])) (fun _ => x)
  simp only [p, sat, oma_sat_ex, oma_sat_equiv, oma_sat_disj, push] at h
  simpa only [or_self] using h x x

lemma oma_irrefl (H : ZF R) (x : M) : ¬R x x := by
  intro hxx
  obtain ⟨a, ha⟩ := oma_singleton H x
  have hx : R x a := (ha x).mpr rfl
  let p : Form := .all (.imp (ex (.mem 0 1)) (ex (conj (.mem 0 1)
    (.all (.imp (.mem 0 2) (neg (.mem 0 1)))))))
  have h := H p (Or.inl (by simp [p, fixed])) (fun _ => x)
  simp only [p, oma_sat_ex, oma_sat_conj, sat, neg, push] at h
  obtain ⟨b, hb, hmin⟩ := h a ⟨x, hx⟩
  rw [(ha b).mp hb] at hmin
  exact hmin x hx hxx

lemma oma_numeral_succ (O : Omega R) (n : ℕ) :
    numeral O (n+1) = O.s (numeral O n) := by
  exact Function.iterate_succ_apply' O.s n O.z

lemma oma_numeral_mem (O : Omega R) (x : M) (n : ℕ) :
    R x (numeral O n) ↔ ∃ k < n, x = numeral O k := by
  induction n with
  | zero =>
    constructor
    · exact fun h => (O.empty_mem x h).elim
    · rintro ⟨k, hk, _⟩
      omega
  | succ n ih =>
    rw [oma_numeral_succ, O.succ_mem, ih]
    constructor
    · rintro (⟨k, hk, he⟩ | he)
      · exact ⟨k, by omega, he⟩
      · exact ⟨n, by omega, he⟩
    · rintro ⟨k, hk, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | rfl
      · exact Or.inl ⟨k, hl, he⟩
      · exact Or.inr he

lemma oma_numeral_injective (H : ZF R) (O : Omega R) : Function.Injective (numeral O) := by
  intro a b h
  rcases lt_trichotomy a b with hlt | he | hgt
  · have hm := (oma_numeral_mem O (numeral O a) b).mpr ⟨a, hlt, rfl⟩
    rw [← h] at hm
    exact (oma_irrefl H _ hm).elim
  · exact he
  · have hm := (oma_numeral_mem O (numeral O b) a).mpr ⟨b, hgt, rfl⟩
    rw [h] at hm
    exact (oma_irrefl H _ hm).elim

lemma oma_compare (H : ZF R) (O : Omega R) (k : ℕ) :
    ∀ x, R x O.ω → R x (numeral O (k+1)) ∨ R (numeral O k) x := by
  let p := disj (.mem 0 1) (.mem 2 0)
  let v := push (numeral O (k+1)) (fun _ => numeral O k)
  have he (x : M) : sat R (push x v) p ↔ R x (numeral O (k+1)) ∨ R (numeral O k) x := by
    exact oma_sat_disj _ _ _
  apply fun x hx => (he x).mp (oma_induction H O p v ?_ ?_ x hx)
  · exact (he _).mpr (Or.inl ((oma_numeral_mem O _ _).mpr ⟨0, by omega, rfl⟩))
  · intro x _ hx
    apply (he _).mpr
    rcases (he x).mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := (oma_numeral_mem O _ _).mp hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact Or.inl ((oma_numeral_mem O _ _).mpr ⟨i+1, by omega, (oma_numeral_succ O i).symm⟩)
      · exact Or.inr ((O.succ_mem _ _).mpr (Or.inr rfl))
    · exact Or.inr ((O.succ_mem _ _).mpr (Or.inl hx))

lemma oma_omega_finite (H : ZF R) (O : Omega R) (P : Form)
    (hP : ∀ x : M, sat R (fun _ => x) P ↔ {y | R y x}.Finite) :
    ∀ x, R x O.ω → {y | R y x}.Finite := by
  let p := ren (fun _ => 0) P
  let v : ℕ → M := fun _ => O.z
  have he (x : M) : sat R (push x v) p ↔ {y | R y x}.Finite :=
    (oma_sat_ren P (push x v) (fun _ => 0)).trans (hP x)
  apply fun x hx => (he x).mp (oma_induction H O p v ?_ ?_ x hx)
  · apply (he _).mpr
    exact Set.finite_empty.subset (fun y hy => (O.empty_mem y hy).elim)
  · intro x _ hx
    apply (he _).mpr
    apply (Set.Finite.insert x ((he x).mp hx)).subset
    intro y hy
    rcases (O.succ_mem y x).mp hy with hm | heq
    · exact Set.mem_insert_of_mem _ hm
    · exact Set.mem_insert_iff.mpr (Or.inl heq)

end OMA.S_mo_124576

open OMA.S_mo_124576

theorem OMA.solution : type_of% @OMA.S_mo_124576.main := by
  intro prf hprf M R H O h Pdef
  obtain ⟨n, hn, hp⟩ := h
  obtain ⟨P, hP⟩ := Pdef
  have hnstd (k : ℕ) : n ≠ numeral O k := by
    intro he
    subst n
    exact oma_no_refutation H (fun _ => O.z) k ((hprf M R H O k).mp hp)
  have hall (k : ℕ) : R (numeral O k) n := by
    rcases oma_compare H O k n hn with hlt | hgt
    · obtain ⟨i, _, hi⟩ := (oma_numeral_mem O _ _).mp hlt
      exact (hnstd i hi).elim
    · exact hgt
  exact (Set.infinite_of_injective_forall_mem (oma_numeral_injective H O) hall)
    (oma_omega_finite H O P hP n hn)
