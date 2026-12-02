import OMAStatements.S_mo_459636
import Mathlib

open OMA.S_mo_459636
open Set Filter Topology

namespace ParafiniteExample

inductive Node
  | source (i : ℕ)
  | key (i j : ℕ)
  | mark (j : ℕ) (b : Bool)
  | flag (b : Bool)
  deriving DecidableEq, Countable

open Node

instance : Infinite Node := Infinite.of_injective source (by intro a b h; cases h; rfl)

def mul : Node → Node → Node
  | source a, key i j => mark j (decide (a = i ∧ a ≤ j))
  | key a b, key i j => flag (decide (a = i ∧ b = j))
  | mark a _, key _ j => flag (decide (a = j))
  | _, _ => flag false

def alg (e : ℕ ≃ Node) : Algebra ℕ where
  symbols := 1
  arity := fun _ => 2
  op := fun _ u => e.symm (mul (e (u 0)) (e (u 1)))

def BC (R : Node → Node → Prop) : Prop :=
  Equivalence R ∧ ∀ a b x y, R a b → R x y → R (mul a x) (mul b y)

def BP (R : Node → Node → Prop) : Prop :=
  BC R ∧ ∃ (k : ℕ) (c : Node → Fin k), (∀ x y, R x y → c x = c y) ∧
    ∀ T, BC T → (∀ x y, T x y → c x = c y) → ∀ x y, T x y → R x y

theorem cong_equiv (e : ℕ ≃ Node) (R : Node → Node → Prop) :
    Cong (alg e) (fun x y => R (e x) (e y)) ↔ BC R := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨⟨fun x => ?_,fun {x y} hxy => ?_,fun {x y z} hxy hyz => ?_⟩,?_⟩
    · simpa using h.refl (e.symm x)
    · simpa using @h.symm (e.symm x) (e.symm y) (by simpa using hxy)
    · simpa using @h.trans (e.symm x) (e.symm y) (e.symm z) (by simpa using hxy) (by simpa using hyz)
    · intro a b x y hab hxy
      have hn (j : Fin 2) : R (e (![e.symm a,e.symm x] j)) (e (![e.symm b,e.symm y] j)) := by
        fin_cases j <;> simp_all
      simpa [alg] using hc (0 : Fin 1) ![e.symm a,e.symm x] ![e.symm b,e.symm y] hn
  · rintro ⟨h,hc⟩
    refine ⟨⟨fun x => h.refl _, fun hxy => h.symm hxy, fun hxy hyz => h.trans hxy hyz⟩,?_⟩
    intro i u v huv
    change Fin 2 → ℕ at u v
    simpa [alg] using hc (e (u 0)) (e (v 0)) (e (u 1)) (e (v 1)) (huv (0 : Fin 2)) (huv (1 : Fin 2))

theorem para_equiv (e : ℕ ≃ Node) (R : Node → Node → Prop) :
    Parafinite (alg e) (fun x y => R (e x) (e y)) ↔ BP R := by
  constructor
  · rintro ⟨hr,k,c,hc,hm⟩
    refine ⟨(cong_equiv e R).mp hr,k,c ∘ e.symm,?_,?_⟩
    · intro a b hab
      exact hc _ _ (by simpa using hab)
    · intro T ht hcol a b hab
      simpa using hm (fun x y => T (e x) (e y)) ((cong_equiv e T).mpr ht)
        (fun x y hxy => by simpa using hcol (e x) (e y) hxy)
        (e.symm a) (e.symm b) (by simpa using hab)
  · rintro ⟨hr,k,c,hc,hm⟩
    refine ⟨(cong_equiv e R).mpr hr,k,c ∘ e,fun x y => hc (e x) (e y),?_⟩
    intro T ht hcol a b hab
    let U := fun x y => T (e.symm x) (e.symm y)
    have hu : BC U := (cong_equiv e U).mp (by simpa [U] using ht)
    exact hm U hu (fun x y hxy => by simpa using hcol (e.symm x) (e.symm y) hxy)
      (e a) (e b) (by simpa [U] using hab)

def normal (s : ℕ → Bool) (f : ℕ → ℕ) : Node → Node
  | source a => source (f a)
  | mark j b => mark j (b && s j)
  | x => x

def rel (s : ℕ → Bool) (f : ℕ → ℕ) (x y : Node) : Prop :=
  normal s f x = normal s f y

theorem compat (s : ℕ → Bool) (f : ℕ → ℕ)
    (hf : ∀ a i j, s j = true → ((a = i ∧ a ≤ j) ↔ (f a = i ∧ f a ≤ j))) :
    BC (rel s f) := by
  have commute (x y : Node) :
      normal s f (mul x y) = normal s f (mul (normal s f x) (normal s f y)) := by
    cases x <;> cases y <;> simp [normal,mul]
    rename_i a i j
    cases h : s j with
    | false => simp
    | true =>
      have eqn : decide (a = i ∧ a ≤ j) = decide (f a = i ∧ f a ≤ j) := by
        by_cases ht : a = i ∧ a ≤ j
        · simp only [decide_eq_true ht,decide_eq_true ((hf a i j h).mp ht)]
        · simp only [decide_eq_false ht,decide_eq_false (mt (hf a i j h).mpr ht)]
      simpa using eqn
  refine ⟨⟨fun _ => rfl,fun h => h.symm,fun h₁ h₂ => h₁.trans h₂⟩,?_⟩
  intro a b x y hab hxy
  exact (commute a x).trans ((congrArg₂ (fun u v => normal s f (mul u v)) hab hxy).trans (commute b y).symm)

def palette : Node → Fin 6
  | source _ => 0
  | key _ _ => 1
  | mark _ false => 2
  | mark _ true => 3
  | flag false => 4
  | flag true => 5

theorem flags {T : Node → Node → Prop} {s : ℕ → Bool}
    (hc : ∀ x y, T x y → palette (normal s id x) = palette (normal s id y))
    {a b : Bool} (h : T (flag a) (flag b)) : a = b := by
  have he := hc _ _ h
  cases a <;> cases b <;> simp_all [normal,palette]

def unbounded (s : ℕ → Bool) : Prop := ∀ n, ∃ j ≥ n, s j = true

theorem positive {s : ℕ → Bool} (hs : unbounded s) : BP (rel s id) := by
  refine ⟨compat s id (by simp),6,palette ∘ normal s id,fun _ _ h => congrArg palette h,?_⟩
  intro T ht hc x y h
  have same := hc x y h
  have tested (k : Node) := ht.2 x y k k h (ht.1.refl k)
  let tag : Node → ℕ := fun x => match x with
    | source _ => 0 | key _ _ => 1 | mark _ _ => 2 | flag _ => 3
  let decode : Fin 6 → ℕ := fun n => if n < 2 then n.val else if n < 4 then 2 else 3
  have classify (v : Node) : decode (palette (normal s id v)) = tag v := by
    cases v with
    | source a => rfl
    | key a b => rfl
    | mark j b => cases b <;> cases h : s j <;> simp [decode,palette,normal,h,tag]
    | flag b => cases b <;> rfl
  have kinds := (classify x).symm.trans ((congrArg decode same).trans (classify y))
  cases x <;> cases y <;> simp_all only [tag, rel,normal,id_eq,Node.source.injEq,
    Node.key.injEq,Node.mark.injEq,Node.flag.injEq]
  all_goals try omega
  case source.source a b =>
    by_contra hab
    obtain ⟨j,hj,hbit⟩ := hs a
    have bad := hc _ _ (tested (key a j))
    simp [mul,normal,hj,hbit,Ne.symm hab,palette] at bad
  case key.key a b i j =>
    have hflag := flags hc (tested (key a b))
    have hij : i = a ∧ j = b := by simpa [mul] using hflag
    exact ⟨hij.1.symm,hij.2.symm⟩
  case flag.flag a b => exact flags hc h
  case mark.mark i a j b =>
    have sameIndex := flags hc (tested (key 0 i))
    have hij : i = j := Eq.symm (show j = i by simpa [mul] using sameIndex)
    subst j
    cases a <;> cases b <;> cases hbit : s i <;> simp_all [normal,palette]

theorem negative {s : ℕ → Bool} (hn : ¬ unbounded s) : ¬ BP (rel s id) := by
  unfold unbounded at hn
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  rintro ⟨_,k,c,hc,hm⟩
  obtain ⟨a,b,hab,hcol⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => c (source (m+n)))
  let f : ℕ → ℕ := fun x => if x = a+n then b+n else x
  have hcompat : BC (rel s f) := compat s f (by
    intro x i j hj
    have hlt : j < n := by
      by_contra! hge
      simpa [hj] using hn j hge
    by_cases hxa : x = a+n
    · subst x
      simp [f,show ¬ a+n ≤ j by omega,show ¬ b+n ≤ j by omega]
    · simp [f,hxa])
  have hpoint (x : Node) : c x = c (normal s f x) := by
    cases x with
    | source i =>
      by_cases h : i = a+n
      · simpa [normal,f,h] using hcol
      · simp [normal,f,h]
    | key i j => rfl
    | flag b => rfl
    | mark j b =>
      apply hc
      cases b <;> cases h : s j <;> simp [rel,normal,h]
  have hsub (x y : Node) (h : rel s f x y) : c x = c y :=
    (hpoint x).trans ((congrArg c h).trans (hpoint y).symm)
  have hmerge : rel s f (source (a+n)) (source (b+n)) := by
    simp [rel,normal,f]
  have hid := hm _ hcompat hsub _ _ hmerge
  simp [rel,normal,hab] at hid

theorem denseTails (b : Bool) : Dense {s : ℕ → Bool | ∃ N, ∀ i ≥ N, s i = b} := by
  intro x
  let seq : ℕ → ℕ → Bool := fun n i => if i < n then x i else b
  have ht : Tendsto seq atTop (𝓝 x) := tendsto_pi_nhds.mpr (fun i =>
    tendsto_nhds_of_eventually_eq ((eventually_gt_atTop i).mono (fun n hn => by simp [seq,hn])))
  exact mem_closure_of_tendsto ht (.of_forall (fun n => ⟨n,fun i hi => by simp [seq,not_lt.mpr hi]⟩))

theorem notFs : ¬ Fs {s : ℕ → Bool | unbounded s} := by
  rintro ⟨F,hF,heq⟩
  let U : ℕ → Set (ℕ → Bool) := fun n => {s | ∃ j ≥ n, s j = true}
  have hopen (n : ℕ) : IsOpen (U n) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨j,hj,hbit⟩
    have h := (continuous_apply j : Continuous (fun s : ℕ → Bool => s j)).isOpen_preimage
      _ (isOpen_discrete ({true} : Set Bool))
    exact Filter.mem_of_superset (h.mem_nhds (show x ∈ _ from hbit)) (fun y hy => ⟨j,hj,hy⟩)
  have hdense (n : ℕ) : Dense (U n) := (denseTails true).mono (by
    rintro x ⟨N,hN⟩
    exact ⟨max n N,le_max_left _ _,hN _ (le_max_right _ _)⟩)
  have hcompl (n : ℕ) : Dense (F n)ᶜ := (denseTails false).mono (by
    rintro x ⟨N,hN⟩ hmem
    have hx : x ∈ {s : ℕ → Bool | unbounded s} := heq ▸ mem_iUnion.mpr ⟨n,hmem⟩
    obtain ⟨j,hj,hbit⟩ := hx N
    simp [hN j hj] at hbit)
  have hd := dense_iInter_of_isOpen_nat
    (fun n => (hopen n).inter (hF n).isOpen_compl)
    (fun n => (hdense n).inter_of_isOpen_right (hcompl n) (hF n).isOpen_compl)
  obtain ⟨x,hx⟩ := hd.nonempty
  have hboth := mem_iInter.mp hx
  have hgood : x ∈ {s : ℕ → Bool | unbounded s} := fun n => (hboth n).1
  rw [heq] at hgood
  obtain ⟨n,hn⟩ := mem_iUnion.mp hgood
  exact (hboth n).2 hn

def coordinate : Node → ℕ
  | mark j _ => j
  | _ => 0

def withBit (b : Bool) : Node → Node
  | mark j a => mark j (a && b)
  | x => x

theorem oneBit (s : ℕ → Bool) (x : Node) : normal s id x = withBit (s (coordinate x)) x := by
  cases x <;> rfl

end ParafiniteExample

open ParafiniteExample

theorem OMA.solution : type_of% @OMA.S_mo_459636.main := by
  classical
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Node) := nonempty_equiv_of_countable
  refine ⟨alg e,?_⟩
  let bits : (ℕ → Bool) → (ℕ × ℕ → Bool) :=
    fun s p => decide (rel s id (e p.1) (e p.2))
  have characterize (s : ℕ → Bool) (x y : ℕ) :
      (bits s (x,y) = true) = rel s id (e x) (e y) := by simp [bits]
  let lift : (ℕ → Bool) → CongSpace (alg e) := fun s =>
    ⟨bits s,by simpa only [characterize] using (cong_equiv e _).mpr (compat s id (by simp))⟩
  have hcont : Continuous lift := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro p
    let test : Bool × Bool → Bool := fun b => decide
      (withBit b.1 (e p.1) = withBit b.2 (e p.2))
    have paircont : Continuous (fun s : ℕ → Bool => (s (coordinate (e p.1)), s (coordinate (e p.2)))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    simpa [test,bits,rel,oneBit,Function.comp_def] using
      (continuous_of_discreteTopology : Continuous test).comp
        paircont
  rintro ⟨F,hF,heq⟩
  apply notFs
  refine ⟨fun n => lift ⁻¹' F n,fun n => (hF n).preimage hcont,?_⟩
  ext s
  have equiv : Parafinite (alg e) (fun x y => (lift s).val (x,y) = true) ↔ unbounded s := by
    simp only [lift,characterize,para_equiv]
    exact ⟨fun h => by_contra fun hn => negative hn h,positive⟩
  change unbounded s ↔ _
  rw [← equiv]
  change lift s ∈ {r : CongSpace (alg e) | Parafinite (alg e) (fun x y => r.val (x,y) = true)} ↔ _
  rw [heq]
  simp
