import OMAStatements.S_mo_231625

open OMA.S_mo_231625

namespace OMA.P_mo_231625

def K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def inside (p : ℝ × ℝ) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1

lemma compactK : IsCompact K := by
  have hc : IsClosed K := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)).of_isClosed_subset hc
  intro p hp
  rcases hp with ⟨a,b,c⟩
  exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩

noncomputable def g (i : Fin 5) (p : ℝ × ℝ) : ℝ × ℝ :=
  if i.val = 0 then (p.1 / 2 + p.2 / 4, p.2 / 4)
  else if i.val = 1 then (p.1 / 4, p.1 / 4 + p.2 / 2)
  else if i.val = 2 then (1/2 + p.1 / 2, p.2 / 2)
  else if i.val = 3 then (p.1 / 2, 1/2 + p.2 / 2)
  else (1/2 - p.1 / 2, 1/2 - p.2 / 2)

lemma g_mem (i : Fin 5) {p : ℝ × ℝ} (hp : p ∈ K) : g i p ∈ K := by
  rcases hp with ⟨a,b,c⟩
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;> norm_num [g] <;> linarith

lemma g_inside (i : Fin 5) {p : ℝ × ℝ} (hp : inside p) : inside (g i p) := by
  rcases hp with ⟨a,b,c⟩
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;> norm_num [g] <;> linarith

noncomputable def F (i : Fin 5) (p : K) : K := ⟨g i p, g_mem i p.property⟩

lemma injF (i : Fin 5) : Function.Injective (F i) := by
  intro p q h
  have h₁ := congrArg (fun x : K => x.val.1) h
  have h₂ := congrArg (fun x : K => x.val.2) h
  change (g i p.val).1 = (g i q.val).1 at h₁
  change (g i p.val).2 = (g i q.val).2 at h₂
  apply Subtype.ext
  apply Prod.ext <;> fin_cases i <;> norm_num [g, Fin.ext_iff] at h₁ h₂ <;> linarith

set_option maxHeartbeats 2000000 in
lemma lipF (i : Fin 5) : LipschitzWith (3/4 : NNReal) (F i) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let D := max |p.val.1 - q.val.1| |p.val.2 - q.val.2|
  have d₁ := abs_le.mp (le_max_left |p.val.1-q.val.1| |p.val.2-q.val.2|)
  have d₂ := abs_le.mp (le_max_right |p.val.1-q.val.1| |p.val.2-q.val.2|)
  have hd : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  change dist (g i p.val) (g i q.val) ≤ ((3/4 : NNReal) : ℝ) * D
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  norm_num
  fin_cases i <;> norm_num [g] <;> constructor <;> apply abs_le.mpr <;>
    constructor <;> dsimp [D] at * <;> linarith [d₁.1,d₁.2,d₂.1,d₂.2]

lemma cover (p : K) : ∃ i q, F i q = p := by
  rcases p.property with ⟨a,b,c⟩
  by_cases hx : 1/2 ≤ p.val.1
  · refine ⟨2, ⟨(2*p.val.1-1, 2*p.val.2), ?_⟩, ?_⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    · apply Subtype.ext; apply Prod.ext <;> norm_num [F,g,Fin.ext_iff] <;> ring
  by_cases hy : 1/2 ≤ p.val.2
  · refine ⟨3, ⟨(2*p.val.1, 2*p.val.2-1), ?_⟩, ?_⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    · apply Subtype.ext; apply Prod.ext <;> norm_num [F,g,Fin.ext_iff] <;> ring
  by_cases hs : p.val.1 + p.val.2 ≤ 1/2
  · by_cases h : p.val.2 ≤ p.val.1
    · refine ⟨0, ⟨(2*p.val.1-2*p.val.2, 4*p.val.2), ?_⟩, ?_⟩
      · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
      · apply Subtype.ext; apply Prod.ext <;> norm_num [F,g,Fin.ext_iff] <;> ring
    · refine ⟨1, ⟨(4*p.val.1, 2*p.val.2-2*p.val.1), ?_⟩, ?_⟩
      · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
      · apply Subtype.ext; apply Prod.ext <;> norm_num [F,g,Fin.ext_iff] <;> ring
  · refine ⟨4, ⟨(1-2*p.val.1, 1-2*p.val.2), ?_⟩, ?_⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
    · apply Subtype.ext; apply Prod.ext <;> norm_num [F,g,Fin.ext_iff] <;> ring

set_option maxHeartbeats 2000000 in
lemma separate (i j : Fin 5) (hij : i ≠ j) (p q : K) (hp : inside p.val) :
    F i p ≠ F j q := by
  intro h
  have h₁ := congrArg (fun x : K => x.val.1) h
  have h₂ := congrArg (fun x : K => x.val.2) h
  change (g i p.val).1 = (g j q.val).1 at h₁
  change (g i p.val).2 = (g j q.val).2 at h₂
  rcases hp with ⟨a,b,c⟩
  rcases q.property with ⟨d,e,f⟩
  fin_cases i <;> fin_cases j <;> (try norm_num at hij) <;> norm_num [g, Fin.ext_iff] at h₁ h₂ <;> linarith

lemma word_inside (w : List (Fin 5)) (p : K) (hp : inside p.val) :
    inside (wordMap F w p).val := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact g_inside i ih

lemma word_separate (w v : List (Fin 5)) (hl : v.length = w.length) (hne : v ≠ w)
    (p q : K) (hp : inside p.val) : wordMap F w p ≠ wordMap F v q := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons i w ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      intro h
      change F i (wordMap F w p) = F j (wordMap F v q) at h
      by_cases he : i = j
      · subst j
        exact ih v (by simpa using hl) (by intro e; subst v; exact hne rfl) (injF i h)
      · exact separate i j he _ _ (word_inside w p hp) h

open BoundedContinuousFunction

noncomputable def T (u : BoundedContinuousFunction (ℕ → Fin 5) K) : BoundedContinuousFunction (ℕ → Fin 5) K :=
  mkOfCompact ⟨fun s => F (s 0) (u (fun n => s (n+1))), by
    have hc : Continuous (fun x : Fin 5 × K => F x.1 x.2) :=
      continuous_prod_of_discrete_left.mpr (fun i => (lipF i).continuous)
    have ht : Continuous (fun s : ℕ → Fin 5 => fun n : ℕ => s (n+1)) :=
      continuous_pi (fun n => continuous_apply (n+1))
    have hh : Continuous (fun s : ℕ → Fin 5 => s 0) := continuous_apply 0
    exact hc.comp (hh.prodMk (u.continuous.comp ht))⟩

lemma contractT : ContractingWith (3/4 : NNReal) T := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro s
  change dist (F (s 0) (u _)) (F (s 0) (v _)) ≤ _
  exact ((lipF (s 0)).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_coe_le_dist _) (by positivity))

lemma diameter (p q : K) : dist p q ≤ 1 := by
  rcases p.property with ⟨a,b,c⟩
  rcases q.property with ⟨d,e,f⟩
  change max |p.val.1-q.val.1| |p.val.2-q.val.2| ≤ 1
  rw [max_le_iff]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end OMA.P_mo_231625

open OMA.P_mo_231625

theorem OMA.solution : type_of% @OMA.S_mo_231625.main := by
  let z : K := ⟨(0,0), by norm_num [K]⟩
  letI : Nonempty K := ⟨z⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compactK
  letI : Nonempty (BoundedContinuousFunction (ℕ → Fin 5) K) := ⟨BoundedContinuousFunction.const _ z⟩
  let π := ContractingWith.fixedPoint T contractT
  have hπ : T π = π := contractT.fixedPoint_isFixedPt
  have code (i : Fin 5) (s : ℕ → Fin 5) : π (prepend i s) = F i (π s) := by
    have h := congrArg (fun u : BoundedContinuousFunction (ℕ → Fin 5) K => u (prepend i s)) hπ
    change F i (π (fun n => s n)) = π (prepend i s) at h
    exact h.symm
  have approx (n : ℕ) (x : K) : ∃ s : ℕ → Fin 5, dist x (π s) ≤ (3/4 : ℝ)^n := by
    induction n generalizing x with
    | zero => exact ⟨fun _ => 0, by simpa using diameter x (π (fun _ => 0))⟩
    | succ n ih =>
      obtain ⟨i,y,rfl⟩ := cover x
      obtain ⟨s,hs⟩ := ih y
      refine ⟨prepend i s, ?_⟩
      rw [code, pow_succ, mul_comm]
      exact ((lipF i).dist_le_mul _ _).trans (by norm_num; gcongr)
  have surj : Function.Surjective π := by
    intro x
    have hc := (isCompact_range π.continuous).isClosed
    have h : x ∈ closure (Set.range π) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ : ∃ n : ℕ, (3/4 : ℝ)^n < ε := exists_pow_lt_of_lt_one hε (by norm_num)
      obtain ⟨s,hs⟩ := approx n x
      exact ⟨π s, ⟨s,rfl⟩, hs.trans_lt hn⟩
    rwa [hc.closure_eq] at h
  refine ⟨K,5,F,π,compactK,?_,π.continuous,surj,code,?_,?_⟩
  · intro i
    let h : ContractingWith (3/4 : NNReal) (F i) := ⟨by norm_num, lipF i⟩
    exact ⟨(lipF i).continuous,injF i,⟨h.fixedPoint _,h.fixedPoint_isFixedPt,fun _ hp => h.fixedPoint_unique hp⟩⟩
  · intro w
    let p : K := ⟨(1/4,1/4), by norm_num [K]⟩
    refine ⟨wordMap F w p,⟨p,rfl⟩,?_⟩
    intro v hl hne ⟨q,hq⟩
    exact word_separate w v hl hne p q (by norm_num [p,inside]) hq.symm
  · exact ⟨0,1,0,z,by decide,⟨z,by apply Subtype.ext; norm_num [F,g,z]⟩,
      ⟨z,by apply Subtype.ext; norm_num [F,g,z]⟩,by apply Subtype.ext; norm_num [F,g,z]⟩
