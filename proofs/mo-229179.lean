import OMAStatements.S_mo_229179
import Mathlib.Tactic
import Mathlib.Algebra.Colimit.Module

/-!
Independent Lean proof of the known Bass-type characterization in the target.
Source: Sebastian Burciu, MathOverflow229179; statement by @Trlstanc, PR114493.
Historical reference: Hyman Bass, Finitistic dimension and a homological
 generalization of semi-primary rings, Trans. AMS95(1960),466-488,
DOI10.2307/1993568 (refereed). No mathematical novelty is claimed.
The argument below is proved for an arbitrary subset stable under left
multiplication: span induction constructs nonzero prefixes; a direct limit
of right-multiplication maps supplies the converse. The Lean code is ours.
-/

namespace D8Bass
open OMA.S_mo_229179

variable {R : Type} [Ring R]

lemma span_extension (I : Set R) (hI : ∀ r a, a∈I → r*a∈I)
    (M : Type) [AddCommGroup M] [Module R M] :
    ∀ m : M, m∈smulSubmodule I M → ∀ p : R, p • m≠0 →
      ∃ a ∈ I, ∃ y : M, (p*a) • y≠0 := by
  classical
  intro m hm
  unfold smulSubmodule at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,y,rfl⟩ := hx
    intro p hp
    exact ⟨a,ha,y,by simpa only [mul_smul] using hp⟩
  | zero =>
    intro p hp
    exact False.elim (hp (by simp))
  | add x y hx hy ihx ihy =>
    intro p hp
    by_cases hx0 : p • x=0
    · exact ihy p (fun hy0 => hp (by simp [smul_add,hx0,hy0]))
    · exact ihx p hx0
  | smul r x hx ih =>
    intro p hp
    obtain ⟨a,ha,y,hh⟩ := ih (p*r) (by simpa only [mul_smul] using hp)
    exact ⟨r*a,hI r a ha,y,by simpa only [mul_assoc] using hh⟩

lemma nil_nakayama (I : Set R) (hI : ∀ r a, a∈I → r*a∈I)
    (hT : IsLeftTNilpotent I) (M : Type) [AddCommGroup M] [Module R M]
    (hM : smulSubmodule I M=⊤) : Subsingleton M := by
  classical
  by_contra hss
  obtain ⟨m0,hm0⟩ : ∃ m : M, m≠0 := by
    by_contra h
    push Not at h
    exact hss ⟨fun a b => (h a).trans (h b).symm⟩
  have hall (m : M) : m∈smulSubmodule I M := by rw [hM];trivial
  let S := {s : R×M // s.1 • s.2≠0}
  have hex (s : S) : ∃ a ∈ I, ∃ y : M, (s.val.1*a) • y≠0 :=
    span_extension I hI M s.val.2 (hall _) s.val.1 s.property
  choose coef hcoef vec hvec using hex
  let step : S → S := fun s => ⟨(s.val.1*coef s,vec s),hvec s⟩
  let s0 : S := ⟨(1,m0),by simpa using hm0⟩
  let sn : ℕ → S := fun n => step^[n] s0
  let seq : ℕ → R := fun n => coef (sn n)
  have hp : ∀ n, seqProd seq n=(sn n).val.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [seqProd,ih]
      change (sn n).val.1*coef (sn n) = (step^[n+1] s0).val.1
      rw [Function.iterate_succ_apply']
  obtain ⟨n,hn⟩ := hT seq (fun n => hcoef (sn n))
  have hz : (sn n).val.1=0 := by rw [← hp n,hn]
  apply (sn n).property
  rw [hz,zero_smul]

lemma radical_left (r a : R) (ha : a∈jacobsonRadical R) : r*a∈jacobsonRadical R := by
  intro s
  simpa only [mul_assoc] using ha (s*r)

lemma forward (hT : IsLeftTNilpotent (jacobsonRadical R))
    (M : Type) [AddCommGroup M] [Module R M]
    (hM : smulSubmodule (jacobsonRadical R) M=⊤) : Subsingleton M :=
  nil_nakayama _ radical_left hT M hM

lemma seqProd_add (a : ℕ → R) (m n : ℕ) :
    seqProd a (m+n) = seqProd a m * seqProd (fun i => a (m+i)) n := by
  induction n with
  | zero => simp [seqProd]
  | succ n ih =>
    change seqProd a (m+n) * a (m+n) =
      seqProd a m * (seqProd (fun i => a (m+i)) n * a (m+n))
    rw [ih,mul_assoc]

def tail (a : ℕ → R) (i j : ℕ) : R := seqProd (fun n => a (i+n)) (j-i)

lemma tail_self (a : ℕ → R) (i : ℕ) : tail a i i=1 := by simp [tail,seqProd]
lemma tail_step (a : ℕ → R) (i : ℕ) : tail a i (i+1)=a i := by simp [tail,seqProd]
lemma tail_zero (a : ℕ → R) (j : ℕ) : tail a 0 j=seqProd a j := by simp [tail]

lemma tail_comp (a : ℕ → R) (i j k : ℕ) (hij : i≤j) (hjk : j≤k) :
    tail a i k=tail a i j*tail a j k := by
  unfold tail
  have h : k-i=(j-i)+(k-j) := by omega
  rw [h,seqProd_add]
  have hf : (fun n => a (i+(j-i+n)))=(fun n => a (j+n)) := by
    funext n
    congr 1
    omega
  rw [hf]

 def transfer (a : ℕ → R) (i j : ℕ) (_h : i≤j) : R →ₗ[R] R where
  toFun r := r*tail a i j
  map_add' r s := add_mul r s _
  map_smul' c r := mul_assoc c r _

instance system (a : ℕ → R) :
    DirectedSystem (fun _ : ℕ => R) ((transfer a) · · ·) where
  map_self := by
    intro i x
    change x*tail a i i=x
    rw [tail_self,mul_one]
  map_map := by
    intro k j i hij hjk x
    change (x*tail a i j)*tail a j k=x*tail a i k
    rw [mul_assoc,← tail_comp a i j k hij hjk]


lemma nakayama_nil (I : Set R)
    (hN : ∀ (M : Type) [AddCommGroup M] [Module R M],
      smulSubmodule I M=⊤ → Subsingleton M) : IsLeftTNilpotent I := by
  classical
  intro a ha
  by_contra h
  push Not at h
  let M := Module.DirectLimit (fun _ : ℕ => R) (transfer a)
  let inc (i : ℕ) : R →ₗ[R] M :=
    Module.DirectLimit.of R ℕ (fun _ : ℕ => R) (transfer a) i
  have hstep (i : ℕ) : inc i 1=a i • inc (i+1) 1 := by
    calc
      inc i 1 = inc (i+1) (transfer a i (i+1) (Nat.le_succ i) 1) :=
        (Module.DirectLimit.of_f (R := R) (ι := ℕ) (G := fun _ : ℕ => R)
          (f := transfer a) (hij := Nat.le_succ i) (x := 1)).symm
      _ = inc (i+1) (a i • (1 : R)) := by
        congr 1
        simp [transfer,tail_step]
      _ = a i • inc (i+1) 1 := map_smul _ _ _
  have he (i : ℕ) : inc i 1∈smulSubmodule I M := by
    rw [hstep i]
    exact Submodule.subset_span ⟨a i,ha i,inc (i+1) 1,rfl⟩
  have htop : smulSubmodule I M=⊤ := by
    apply top_unique
    intro z hz
    obtain ⟨i,r,rfl⟩ := Module.DirectLimit.exists_of z
    change inc i r∈smulSubmodule I M
    have hr : inc i r=r • inc i 1 := by
      rw [← map_smul]
      simp
    rw [hr]
    exact Submodule.smul_mem _ r (he i)
  have hss : Subsingleton M := hN M htop
  have hz : inc 0 1=0 := @Subsingleton.elim M hss _ _
  obtain ⟨j,hj,hzj⟩ := Module.DirectLimit.of.zero_exact hz
  apply h j
  simpa [transfer,tail_zero] using hzj

lemma full (R : Type) [Ring R] :
    IsLeftTNilpotent (jacobsonRadical R) ↔
      ∀ (M : Type) [AddCommGroup M] [Module R M],
        smulSubmodule (jacobsonRadical R) M=⊤ → Subsingleton M := by
  constructor
  · exact forward
  · exact nakayama_nil _

end D8Bass

theorem OMA.solution : type_of% @OMA.S_mo_229179.main := by
  exact D8Bass.full
