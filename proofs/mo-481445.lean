import OMAStatements.S_mo_481445

open OMA.S_mo_481445

namespace Anti

def atom (x : ℕ → Bool) (w : Word) : ℝ := if w=pref x w.length then 1 else 0

theorem pref_len (x : ℕ → Bool) (n : ℕ) : (pref x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref,ih]

theorem run_prefix (P : Word → Bool) (n : ℕ) : pref (opposite P) n=run P n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref,run,opposite,ih]

theorem run_realizes (P : Word → Bool) (n : ℕ) :
    opposite P n = !(P (pref (opposite P) n)) := by rw [run_prefix]; rfl

theorem notComp : Computable Bool.not := (Primrec.dom_bool fun b => !b).to_comp

theorem run_comp (P : Word → Bool) (hP : Computable P) : Computable (opposite P) := by
  have upd : Computable fun w : Word => (!(P w)) :: w :=
    Computable.list_cons.comp (notComp.comp hP) Computable.id
  have hc := Computable.nat_rec (σ:=Word) (h:=fun (_ : ℕ) (v : ℕ × Word) => (!(P v.2)) :: v.2)
    Computable.id (Computable.const ([] : Word)) (upd.comp (Computable.snd.comp Computable.snd)).to₂
  have hc' : Computable (run P) := hc.of_eq (by intro n; induction n <;> simp_all [run])
  exact notComp.comp (hP.comp hc')

theorem pref_comp (x : ℕ → Bool) (hx : Computable x) : Computable (pref x) := by
  have upd : Computable fun v : ℕ × Word => x v.1 :: v.2 :=
    Computable.list_cons.comp (hx.comp Computable.fst) Computable.snd
  have hc := Computable.nat_rec (σ:=Word) (h:=fun (_ : ℕ) (v : ℕ × Word) => x v.1 :: v.2)
    Computable.id (Computable.const ([] : Word)) (upd.comp Computable.snd).to₂
  exact hc.of_eq (by intro n; induction n <;> simp_all [pref])

theorem range_computable (x : ℕ → Bool) :
    Computable x ↔ ∃ P : Word → Bool, Computable P ∧ opposite P=x := by
  constructor
  · intro hx
    let P : Word → Bool := fun w => !(x w.length)
    refine ⟨P,notComp.comp (hx.comp Primrec.list_length.to_comp),?_⟩
    funext n
    rw [run_realizes]
    simp [P,pref_len]
  · rintro ⟨P,h,rfl⟩
    exact run_comp P h

theorem atom_mass (x : ℕ → Bool) : mass (atom x) := by
  refine ⟨by simp [atom,pref],fun w => by unfold atom; split_ifs <;> norm_num,?_⟩
  intro w
  simp only [atom,List.length_cons,pref,List.cons.injEq]
  cases h : x w.length <;> split_ifs <;> grind

theorem atom_enum (x : ℕ → Bool) (hx : Computable x) : lowerEnum (atom x) := by
  let same (w : Word) := decide (w=pref x w.length)
  have dec : Computable same :=
    Primrec.eq.decide.to_comp.comp Computable.id ((pref_comp x hx).comp Primrec.list_length.to_comp)
  let code (w : Word) : ℕ × ℕ := (cond (same w) 1 0,0)
  have ccode : Computable code :=
    (Computable.cond dec (Computable.const (1:ℕ)) (Computable.const 0)).pair (Computable.const 0)
  refine ⟨fun w _ => code w,(ccode.comp Computable.fst).to₂,?_⟩
  intro w
  have val : rationalValue (code w) = atom x w := by
    dsimp only [code,same,rationalValue,atom]
    generalize (pref x w.length) = z
    by_cases h : w=z <;> simp [h]
  exact ⟨monotone_const,fun _ => val.le,fun q hq => ⟨0,val.symm ▸ hq⟩⟩

theorem effective_not_random (x : ℕ → Bool) (hx : Computable x) : ¬fairRandom x := by
  intro hr
  obtain ⟨K,hK⟩ := hr _ (atom_mass x) (atom_enum x hx)
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have h := hK n
  simp [atom,pref_len] at h
  have t : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  linarith

theorem budget (M : Word → ℝ) (hm : mass M) (x : ℕ → Bool) (hx : leastLikely M x) :
    ∀ n : ℕ, 2^n*M (pref x n) ≤ M [] := by
  intro n
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have part := hm.2.2 (pref x n)
    have less := hx n
    have next : 2*M (x n::pref x n) ≤ M (pref x n) := by
      cases h : x n <;> simp [h] at less ⊢ <;> linarith
    rw [pow_succ,pref,mul_assoc]
    exact (mul_le_mul_of_nonneg_left next (by positivity)).trans ih

theorem least_exists (M : Word → ℝ) : ∃ x, leastLikely M x := by
  classical
  let P : Word → Bool := fun w => decide (M (false::w) ≤ M (true::w))
  refine ⟨opposite P,fun n => ?_⟩
  let w := pref (opposite P) n
  have bit : opposite P n = !(P w) := run_realizes P n
  change M (opposite P n :: w) ≤ M ((! (opposite P n)) :: w)
  rw [bit]
  by_cases e : M (false::w) ≤ M (true::w)
  · simp [P,e]
  · simpa [P,e] using le_of_not_ge e

theorem ideal (M : Word → ℝ) (hM : universal M) (x : ℕ → Bool) (h : leastLikely M x) :
    fairRandom x ∧ ¬Computable x := by
  have random : fairRandom x := by
    intro f hf he
    obtain ⟨C,pos,major⟩ := hM.2.2 f hf he
    refine ⟨C*M [],fun n => ?_⟩
    calc
      2^n*f (pref x n) ≤ 2^n*(C*M (pref x n)) :=
        mul_le_mul_of_nonneg_left (major _) (by positivity)
      _ = C*(2^n*M (pref x n)) := by ring
      _ ≤ C*M [] := mul_le_mul_of_nonneg_left (budget M hM.1 x h n) pos.le
  exact ⟨random,fun e => effective_not_random x e random⟩

def permBit (m b : Bool) : Bool := cond m (!b) b

def relabel (mask : ℕ → Bool) : Word → Word
  | [] => []
  | b::w => permBit (mask w.length) b :: relabel mask w

theorem relabel_length (m : ℕ → Bool) (w : Word) : (relabel m w).length=w.length := by
  induction w <;> simp_all [relabel]

theorem twice (m : ℕ → Bool) (w : Word) : relabel m (relabel m w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [relabel,relabel_length,ih,List.cons.injEq,and_true]
    cases m w.length <;> cases b <;> rfl

theorem relabel_pref (m x : ℕ → Bool) (n : ℕ) :
    relabel m (pref (fun i => permBit (m i) (x i)) n)=pref x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pref,relabel,pref_len,ih,List.cons.injEq,and_true]
    cases m n <;> cases x n <;> rfl

theorem relabel_comp (m : ℕ → Bool) (hm : Primrec m) : Computable (relabel m) := by
  have pf : Primrec₂ permBit := (Primrec.cond Primrec.fst
    ((Primrec.dom_bool fun b => !b).comp Primrec.snd) Primrec.snd).to₂
  let h (_ : Word) (z : Bool × Word × Word) := permBit (m z.2.1.length) z.1 :: z.2.2
  have step : Primrec₂ h :=
    ((Primrec.list_cons.comp (pf.comp
      (hm.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))) Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).comp Primrec.snd).to₂
  have full := Primrec.list_rec (h:=h) Primrec.id (Primrec.const ([] : Word)) step
  apply full.to_comp.of_eq
  intro w
  induction w <;> simp_all [h,relabel]

theorem changed_mass (m : ℕ → Bool) (f : Word → ℝ) (hf : mass f) : mass (f ∘ relabel m) := by
  refine ⟨hf.1,fun w => hf.2.1 _,?_⟩
  intro w
  have split := hf.2.2 (relabel m w)
  simp only [Function.comp_apply,relabel]
  cases h : m w.length
  · exact split
  · simpa [permBit,add_comm] using split

theorem changed_enum (m : ℕ → Bool) (hm : Primrec m) (f : Word → ℝ) (hf : lowerEnum f) :
    lowerEnum (f ∘ relabel m) := by
  obtain ⟨a,ca,cert⟩ := hf
  exact ⟨fun w s => a (relabel m w) s,(ca.comp ((relabel_comp m hm).comp Computable.fst)
    Computable.snd).to₂,fun w => cert _⟩

theorem changed_universal (m : ℕ → Bool) (hm : Primrec m) (M : Word → ℝ) (hM : universal M) :
    universal (M ∘ relabel m) := by
  refine ⟨changed_mass _ _ hM.1,changed_enum _ hm _ hM.2.1,?_⟩
  intro f hf ef
  obtain ⟨C,hC,dom⟩ := hM.2.2 _ (changed_mass m f hf) (changed_enum m hm f ef)
  exact ⟨C,hC,fun w => by simpa [Function.comp_apply,twice] using dom (relabel m w)⟩

theorem finite_mask (f : ℕ → Bool) (k : ℕ) : ∃ m : ℕ → Bool, Primrec m ∧ ∀ i<k, m i=f i := by
  induction k with
  | zero => exact ⟨fun _ => false,Primrec.const _,by omega⟩
  | succ k ih =>
    obtain ⟨m,hm,ok⟩ := ih
    let b := fun i : ℕ => cond (decide (i=k)) (f k) (m i)
    refine ⟨b,Primrec.cond (Primrec.eq.decide.comp Primrec.id (Primrec.const k))
      (Primrec.const _) hm,?_⟩
    intro i hi
    by_cases e : i=k
    · simp [b,e]
    · simp [b,e,ok i (by omega)]

theorem prescribed (M : Word → ℝ) (hM : universal M) (f : ℕ → Bool) (k : ℕ) :
    ∃ U x, universal U ∧ leastLikely U x ∧ ∀ i<k, x i=f i := by
  obtain ⟨x,g⟩ := least_exists M
  obtain ⟨m,hm,agree⟩ := finite_mask (fun i => decide (x i ≠ f i)) k
  refine ⟨M ∘ relabel m,fun i => permBit (m i) (x i),changed_universal _ hm _ hM,?_,?_⟩
  · intro n
    simp only [Function.comp_apply,relabel,pref_len,relabel_pref]
    have old := g n
    cases h : m n <;> cases e : x n <;> simpa [permBit,h,e] using old
  · intro i hi
    change permBit (m i) (x i) = f i
    rw [agree i hi]
    cases x i <;> cases f i <;> rfl

end Anti

open Anti

theorem OMA.solution : type_of% @OMA.S_mo_481445.main :=
  ⟨run_realizes,range_computable,effective_not_random,least_exists,
    fun M x hM hx => budget M hM x hx,fun M x hM hx => ideal M hM x hx,prescribed⟩
