import OMAReductions.R_oeis_a275972_R1

-- Step oeis-a275972.R1.H1: hypothesis H1 of reduction oeis-a275972.R1

/-! RESEARCH ATTEMPT (local). Four-part strict knapsack partitions are encoded by their gaps; inclusion-exclusion over the 13 subset-sum coincidence patterns gives an exact formula for their count as a signed sum of restricted-partition counts W (proved in Lean). A finite-difference operator of period 420 annihilates that formula, so the two adjacent comparisons reduce to a finite table checked by decide +kernel and propagated by induction. -/

/-!
RESEARCH ATTEMPT (local): A275972 exact size-four comparison.
Formula and certificate implication are independently Lean verified.
The complete finite certificate is verified by decide +kernel.
-/

namespace OMA.KnapsackFourFormula

def W : List ℕ → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | w::ws, n => ∑ i ∈ Finset.range (n/w), W ws (n-w*(i+1))

def wt : List ℕ → List ℕ → ℕ
  | w::ws,x::xs => w*x+wt ws xs
  | _,_ => 0

def T : List ℕ → ℕ → Finset (List ℕ)
  | [],n => if n=0 then {[]} else ∅
  | w::ws,n => (Finset.range (n/w)).biUnion fun i =>
    (T ws (n-w*(i+1))).image (fun xs => (i+1)::xs)

private theorem mem_T (ws : List ℕ) (hp : ∀ w∈ws,0<w) (n : ℕ) (l : List ℕ) :
    l∈T ws n ↔ l.length=ws.length ∧ (∀ x∈l,0<x) ∧ wt ws l=n := by
  induction ws generalizing n l with
  | nil =>
    cases l <;> by_cases h : n=0 <;> simp [T,wt,h,eq_comm]
  | cons w ws ih =>
    have hw := hp w (by simp)
    have hs : ∀ v∈ws,0<v := fun v hv=>hp v (by simp [hv])
    cases l with
    | nil => simp [T]
    | cons x xs =>
      simp only [T,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.mem_cons,wt]
      constructor
      · rintro ⟨i,hi,ys,hy,hx,hxs⟩
        subst x
        subst xs
        obtain ⟨hlen,hpos,he⟩ := (ih hs _ _).mp hy
        have hb : w*(i+1) ≤ n := by
          have := (Nat.le_div_iff_mul_le hw).mp (Nat.succ_le_of_lt hi)
          simpa [Nat.mul_comm] using this
        refine ⟨hlen,?_,by omega⟩
        intro x hx
        rcases hx with rfl|hx
        · omega
        · exact hpos _ hx
      · rintro ⟨hlen,hpos,he⟩
        have hx : 0<x := hpos x (Or.inl rfl)
        have hh : x-1+1=x := by omega
        refine ⟨x-1,?_,xs,?_,hh,rfl⟩
        · have hb : x≤n/w := (Nat.le_div_iff_mul_le hw).mpr (by
            rw [mul_comm]
            omega)
          omega
        · apply (ih hs _ _).mpr
          refine ⟨hlen,fun z hz=>hpos z (Or.inr hz),?_⟩
          rw [hh]
          omega

private theorem card_T (ws : List ℕ) (hp : ∀ w∈ws,0<w) (n : ℕ) :
    ((T ws n).card : ℤ) = W ws n := by
  induction ws generalizing n with
  | nil => by_cases h : n=0 <;> simp [T,W,h]
  | cons w ws ih =>
    have hs : ∀ v∈ws,0<v := fun v hv=>hp v (by simp [hv])
    simp only [T,W]
    rw [Finset.card_biUnion]
    · push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have hh : Function.Injective (fun xs : List ℕ => (i+1)::xs) := by
        intro a b h; simpa using h
      rw [Finset.card_image_of_injective _ hh, ih hs]
    · intro i hi j hj hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hli hlj
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hli
      obtain ⟨b,hb,hf⟩ := Finset.mem_image.mp hlj
      rw [← he] at hf
      simp at hf
      omega

def gp (p : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → Bool
  | [a,b,c,d] => p a b c d
  | _ => false

def valid (a b c d : ℕ) : Bool :=
  decide (c≠a ∧ c+d≠a ∧ d≠a ∧ d≠a+b ∧ d≠2*a+b ∧ d≠b)

private theorem t4_cases {l : List ℕ} {n : ℕ} (hl : l∈T [4,3,2,1] n) :
    ∃ a b c d : ℕ, l=[a,b,c,d] := by
  apply List.length_eq_four.mp
  exact (mem_T _ (by decide) _ _).mp hl |>.1

def r1 (_a _b _c _d : ℕ) : Bool := decide (_c=_a)

private theorem rel1 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r1 l)).card : ℤ) = W [6,3,1] n := by
  rw [← card_T [6,3,1] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b,d] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b,d] => [a,b,a,d] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r1] at hR
    apply (mem_T [6,3,1] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [6,3,1] (by decide) n _).mp hl
    obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r1] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r1] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [6,3,1] (by decide) n _).mp hl
    obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r2 (_a _b _c _d : ℕ) : Bool := decide (_c+_d=_a)

private theorem rel2 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r2 l)).card : ℤ) = W [6,5,3] n := by
  rw [← card_T [6,5,3] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [c,d,b] | _ => []
  let g : List ℕ → List ℕ := fun | [c,d,b] => [c+d,b,c,d] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r2] at hR
    apply (mem_T [6,5,3] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [6,5,3] (by decide) n _).mp hl
    obtain ⟨c,d,b,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r2] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r2] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [6,5,3] (by decide) n _).mp hl
    obtain ⟨c,d,b,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r3 (_a _b _c _d : ℕ) : Bool := decide (_d=_a)

private theorem rel3 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r3 l)).card : ℤ) = W [5,3,2] n := by
  rw [← card_T [5,3,2] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b,c] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b,c] => [a,b,c,a] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r3] at hR
    apply (mem_T [5,3,2] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [5,3,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r3] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r3] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [5,3,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r4 (_a _b _c _d : ℕ) : Bool := decide (_d=_a ∧ _c=_a)

private theorem rel4 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r4 l)).card : ℤ) = W [7,3] n := by
  rw [← card_T [7,3] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b] => [a,b,a,a] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r4] at hR
    apply (mem_T [7,3] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [7,3] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r4] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r4] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [7,3] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]

def r5 (_a _b _c _d : ℕ) : Bool := decide (_d=_a+_b)

private theorem rel5 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r5 l)).card : ℤ) = W [5,4,2] n := by
  rw [← card_T [5,4,2] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b,c] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b,c] => [a,b,c,a+b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r5] at hR
    apply (mem_T [5,4,2] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [5,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r5] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r5] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [5,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r6 (_a _b _c _d : ℕ) : Bool := decide (_d=_a+_b ∧ _c=_a)

private theorem rel6 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r6 l)).card : ℤ) = W [7,4] n := by
  rw [← card_T [7,4] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b] => [a,b,a,a+b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r6] at hR
    apply (mem_T [7,4] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [7,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r6] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r6] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [7,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]

def r7 (_a _b _c _d : ℕ) : Bool := decide (_d=2*_a+_b)

private theorem rel7 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r7 l)).card : ℤ) = W [6,4,2] n := by
  rw [← card_T [6,4,2] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b,c] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b,c] => [a,b,c,2*a+b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r7] at hR
    apply (mem_T [6,4,2] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [6,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r7] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r7] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [6,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r8 (_a _b _c _d : ℕ) : Bool := decide (_d=2*_a+_b ∧ _c=_a)

private theorem rel8 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r8 l)).card : ℤ) = W [8,4] n := by
  rw [← card_T [8,4] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b] => [a,b,a,2*a+b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r8] at hR
    apply (mem_T [8,4] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [8,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r8] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r8] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [8,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]

def r9 (_a _b _c _d : ℕ) : Bool := decide (_d=_b)

private theorem rel9 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r9 l)).card : ℤ) = W [4,4,2] n := by
  rw [← card_T [4,4,2] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b,c] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b,c] => [a,b,c,b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r9] at hR
    apply (mem_T [4,4,2] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [4,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r9] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r9] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [4,4,2] (by decide) n _).mp hl
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (by simpa using hi.1)
    simp [g,f]

def r10 (_a _b _c _d : ℕ) : Bool := decide (_d=_b ∧ _c=_a)

private theorem rel10 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r10 l)).card : ℤ) = W [6,4] n := by
  rw [← card_T [6,4] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,b] | _ => []
  let g : List ℕ → List ℕ := fun | [a,b] => [a,b,a,b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r10] at hR
    apply (mem_T [6,4] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [6,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r10] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r10] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [6,4] (by decide) n _).mp hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]

def r11 (_a _b _c _d : ℕ) : Bool := decide (_d=_a ∧ _d=_b)

private theorem rel11 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r11 l)).card : ℤ) = W [8,2] n := by
  rw [← card_T [8,2] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a,c] | _ => []
  let g : List ℕ → List ℕ := fun | [a,c] => [a,a,c,a] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r11] at hR
    apply (mem_T [8,2] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [8,2] (by decide) n _).mp hl
    obtain ⟨a,c,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r11] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r11] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [8,2] (by decide) n _).mp hl
    obtain ⟨a,c,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]

def r12 (_a _b _c _d : ℕ) : Bool := decide (_d=_a ∧ _d=_b ∧ _c=_a)

private theorem rel12 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r12 l)).card : ℤ) = W [10] n := by
  rw [← card_T [10] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [a] | _ => []
  let g : List ℕ → List ℕ := fun | [a] => [a,a,a,a] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r12] at hR
    apply (mem_T [10] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [10] (by decide) n _).mp hl
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r12] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r12] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [10] (by decide) n _).mp hl
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hi.1)
    simp [g,f]

def r13 (_a _b _c _d : ℕ) : Bool := decide (_c+_d=_a ∧ _d=_b)

private theorem rel13 (n : ℕ) :
    (((T [4,3,2,1] n).filter (fun l => gp r13 l)).card : ℤ) = W [8,6] n := by
  rw [← card_T [8,6] (by decide) n]
  norm_cast
  let f : List ℕ → List ℕ := fun | [a,b,c,d] => [b,c] | _ => []
  let g : List ℕ → List ℕ := fun | [b,c] => [b+c,b,c,b] | _ => []
  apply Finset.card_nbij' f g
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp [gp,r13] at hR
    apply (mem_T [8,6] (by decide) n _).mpr
    simp [f,wt]
    omega
  · intro l hl
    have hi := (mem_T [8,6] (by decide) n _).mp hl
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [wt] at hi
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [g,wt]
      omega
    · simp [g,gp,r13] <;> omega
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    simp [gp,r13] at hR
    simp [f,g]
    omega
  · intro l hl
    have hi := (mem_T [8,6] (by decide) n _).mp hl
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (by simpa using hi.1)
    simp [g,f]


private theorem gap_indicator {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    (if valid a b c d then (1:ℤ) else 0) =
    1 - (if r1 a b c d then 1 else 0) - (if r2 a b c d then 1 else 0) - (if r3 a b c d then 1 else 0) + (if r4 a b c d then 1 else 0) - (if r5 a b c d then 1 else 0) + (if r6 a b c d then 1 else 0) - (if r7 a b c d then 1 else 0) + (if r8 a b c d then 1 else 0) - (if r9 a b c d then 1 else 0) + (if r10 a b c d then 1 else 0) + (if r11 a b c d then 1 else 0) - (if r12 a b c d then 1 else 0) + (if r13 a b c d then 1 else 0) := by
  by_cases hca : c=a
  · have hn : c+d≠a := by omega
    simp [valid,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,hca,hn]
    split_ifs <;> omega
  · simp [valid,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,hca]
    split_ifs <;> omega

private theorem card_filter_sum (s : Finset (List ℕ)) (p : List ℕ → Bool) :
    ((s.filter fun l => p l).card : ℤ) = ∑ l ∈ s, if p l then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

def countGap (n : ℕ) : ℕ := ((T [4,3,2,1] n).filter fun l => gp valid l).card

private theorem countGap_inc_exc (n : ℕ) :
    (countGap n : ℤ) =
      ((T [4,3,2,1] n).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r1 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r2 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r3 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r4 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r5 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r6 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r7 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r8 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r9 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r10 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r11 l)).card : ℤ) - (((T [4,3,2,1] n).filter (fun l => gp r12 l)).card : ℤ) + (((T [4,3,2,1] n).filter (fun l => gp r13 l)).card : ℤ) := by
  simp only [countGap,card_filter_sum]
  have hc : ((T [4,3,2,1] n).card : ℤ) = ∑ _ ∈ T [4,3,2,1] n, (1:ℤ) := by simp
  rw [hc]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨a,b,c,d,rfl⟩ := t4_cases hl
  have hi := (mem_T [4,3,2,1] (by decide) n _).mp hl
  simp [wt] at hi
  simp only [gp]
  apply gap_indicator <;> omega

theorem countGap_formula (n : ℕ) : (countGap n : ℤ) =
  W [4,3,2,1] n - W [6,3,1] n - W [6,5,3] n -
  W [5,3,2] n + W [7,3] n - W [5,4,2] n + W [7,4] n -
  W [6,4,2] n + W [8,4] n - W [4,4,2] n + W [6,4] n +
  W [8,2] n - W [10] n + W [8,6] n := by
  rw [countGap_inc_exc,card_T _ (by decide),rel1,rel2,rel3,rel4,rel5,rel6,rel7,rel8,rel9,rel10,rel11,rel12,rel13]

def Good (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A=B

instance (s : Finset ℕ) : Decidable (Good s) := by
  unfold Good
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem good_quad_iff {x y z t : ℕ} (hx : 0<x) (hxy : x<y) (hyz : y<z) (hzt : z<t) :
    Good {x,y,z,t} ↔ z≠x+y ∧ t≠x+y ∧ t≠x+z ∧ t≠y+z ∧ t≠x+y+z ∧ x+t≠y+z := by
  have h1 : x≠y := by omega
  have h2 : x≠z := by omega
  have h3 : x≠t := by omega
  have h4 : y≠z := by omega
  have h5 : y≠t := by omega
  have h6 : z≠t := by omega
  constructor
  · intro hg
    have hg' (A B : Finset ℕ) (ha : A⊆{x,y,z,t}) (hb : B⊆{x,y,z,t})
        (h : A.sum id=B.sum id) : A=B :=
      hg A (Finset.mem_powerset.mpr ha) B (Finset.mem_powerset.mpr hb) h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro he
      have heq := hg' {x,y} {z} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hc := congrArg Finset.card heq
      simp [h1,h2,h3,h4,h5,h6] at hc
    · intro he
      have heq := hg' {x,y} {t} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hc := congrArg Finset.card heq
      simp [h1,h2,h3,h4,h5,h6] at hc
    · intro he
      have heq := hg' {x,z} {t} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hc := congrArg Finset.card heq
      simp [h1,h2,h3,h4,h5,h6] at hc
    · intro he
      have heq := hg' {y,z} {t} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hc := congrArg Finset.card heq
      simp [h1,h2,h3,h4,h5,h6] at hc
    · intro he
      have heq := hg' {x,y,z} {t} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hc := congrArg Finset.card heq
      simp [h1,h2,h3,h4,h5,h6] at hc
    · intro he
      have heq := hg' {x,t} {y,z} (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
        (by simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6]; omega)
      have hm : x∈({x,t} : Finset ℕ) := by simp
      rw [heq] at hm
      simp [h1,h2] at hm
  · rintro ⟨h7,h8,h9,h10,h11,h12⟩
    intro A ha B hb heq
    have ass : ∀ U ∈ ({x,y,z,t} : Finset ℕ).powerset,
      U = ∅ ∨
      U = {x} ∨
      U = {y} ∨
      U = {x,y} ∨
      U = {z} ∨
      U = {x,z} ∨
      U = {y,z} ∨
      U = {x,y,z} ∨
      U = {t} ∨
      U = {x,t} ∨
      U = {y,t} ∨
      U = {x,y,t} ∨
      U = {z,t} ∨
      U = {x,z,t} ∨
      U = {y,z,t} ∨
      U = {x,y,z,t} := by
      intro U hU
      simp only [Finset.powerset_insert,Finset.mem_union,Finset.mem_image] at hU
      aesop
    rcases ass A ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ass B hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6] at heq ⊢ <;> try omega

private theorem gap_good_iff {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    valid a b c d = true ↔ Good {a,a+b,a+b+c,a+b+c+d} := by
  rw [good_quad_iff ha (by omega) (by omega) (by omega)]
  simp [valid]
  omega

def parts4 (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc 1 n).powerset.filter (fun s => s.sum id=n ∧ Good s)).filter fun s=>s.card=4)

private theorem mem_parts4 {s : Finset ℕ} {n : ℕ} :
    s∈parts4 n ↔ s⊆Finset.Icc 1 n ∧ s.sum id=n ∧ Good s ∧ s.card=4 := by
  simp only [parts4,Finset.mem_filter,Finset.mem_powerset]
  tauto

private theorem sort_quad {x y z t : ℕ} (hxy : x<y) (hyz : y<z) (hzt : z<t) :
    ({x,y,z,t} : Finset ℕ).sort = [x,y,z,t] := by
  rw [Finset.sort_insert (r := (·≤·))]
  · rw [Finset.sort_insert (r := (·≤·))]
    · rw [Finset.sort_insert (r := (·≤·))]
      · simp
      · simp; omega
      · simp; omega
    · simp; omega
    · simp; omega
  · simp; omega
  · simp; omega

private theorem parts4_sorted {n : ℕ} {s : Finset ℕ} (hs : s∈parts4 n) :
    ∃ x y z t, 0<x ∧ x<y ∧ y<z ∧ z<t ∧ x+y+z+t=n ∧
      Good {x,y,z,t} ∧ s={x,y,z,t} ∧ s.sort=[x,y,z,t] := by
  obtain ⟨hsub,hsum,hg,hcard⟩ := mem_parts4.mp hs
  have hlen : s.sort.length=4 := by simpa using hcard
  obtain ⟨x,y,z,t,hSort⟩ := List.length_eq_four.mp hlen
  have hset := Finset.sort_toFinset (r:=(·≤·)) s
  rw [hSort] at hset
  simp at hset
  have horder := (Finset.sortedLT_sort s).pairwise
  rw [hSort] at horder
  simp at horder
  have hxy : x<y := by tauto
  have hyz : y<z := by tauto
  have hzt : z<t := by tauto
  have h1 : x≠y := by omega
  have h2 : x≠z := by omega
  have h3 : x≠t := by omega
  have h4 : y≠z := by omega
  have h5 : y≠t := by omega
  have h6 : z≠t := by omega
  rw [← hset] at hsub hsum hg
  simp [Finset.insert_subset_iff] at hsub
  simp [Finset.sum_insert,h1,h2,h3,h4,h5,h6] at hsum
  exact ⟨x,y,z,t,by omega,hxy,hyz,hzt,by omega,hg,hset.symm,hSort⟩

def fromGap : List ℕ → Finset ℕ
  | [a,b,c,d] => {a,a+b,a+b+c,a+b+c+d}
  | _ => ∅

def toGap (s : Finset ℕ) : List ℕ :=
  match s.sort with
  | [x,y,z,t] => [x,y-x,z-y,t-z]
  | _ => []

theorem parts4_gap_count (n : ℕ) : (parts4 n).card = countGap n := by
  unfold countGap
  apply Finset.card_nbij' toGap fromGap
  · intro s hs
    obtain ⟨x,y,z,t,hx,hxy,hyz,hzt,hsum,hg,hset,hSort⟩ := parts4_sorted hs
    have hG : Good {x,x+(y-x),x+(y-x)+(z-y),x+(y-x)+(z-y)+(t-z)} := by
      rw [Nat.add_sub_of_le (by omega : x≤y),Nat.add_sub_of_le (by omega : y≤z),
        Nat.add_sub_of_le (by omega : z≤t)]
      exact hg
    apply Finset.mem_filter.mpr
    constructor
    · simp only [toGap,hSort]
      apply (mem_T [4,3,2,1] (by decide) n _).mpr
      simp [wt]
      omega
    · simp only [toGap,hSort,gp]
      exact (gap_good_iff hx (by omega) (by omega) (by omega)).mpr hG
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp only [gp] at hR
    have ha : 0<a := by omega
    have hb : 0<b := by omega
    have hc : 0<c := by omega
    have hd : 0<d := by omega
    have h1 : a≠a+b := by omega
    have h2 : a≠a+b+c := by omega
    have h3 : a≠a+b+c+d := by omega
    have h4 : a+b≠a+b+c := by omega
    have h5 : a+b≠a+b+c+d := by omega
    have h6 : a+b+c≠a+b+c+d := by omega
    have hna : a ∉ ({a+b,a+b+c,a+b+c+d} : Finset ℕ) := by simp; omega
    have hnb : a+b ∉ ({a+b+c,a+b+c+d} : Finset ℕ) := by simp; omega
    have hnc : a+b+c ∉ ({a+b+c+d} : Finset ℕ) := by simp; omega
    apply mem_parts4.mpr
    simp only [fromGap]
    refine ⟨?_,?_,(gap_good_iff ha hb hc hd).mp hR,?_⟩
    · simp [Finset.insert_subset_iff]; omega
    · rw [Finset.sum_insert hna,Finset.sum_insert hnb,Finset.sum_insert hnc,Finset.sum_singleton]
      simp only [id_eq]
      omega
    · rw [Finset.card_insert_of_notMem hna,Finset.card_insert_of_notMem hnb,Finset.card_insert_of_notMem hnc]
      simp
  · intro s hs
    obtain ⟨x,y,z,t,hx,hxy,hyz,hzt,hsum,hg,hset,hSort⟩ := parts4_sorted hs
    simp only [toGap,hSort,fromGap]
    rw [Nat.add_sub_of_le (by omega : x≤y),Nat.add_sub_of_le (by omega : y≤z),
      Nat.add_sub_of_le (by omega : z≤t)]
    exact hset.symm
  · intro l hl
    obtain ⟨hT,hR⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,b,c,d,rfl⟩ := t4_cases hT
    have hi := (mem_T [4,3,2,1] (by decide) n _).mp hT
    simp [wt] at hi
    simp only [fromGap,toGap]
    rw [sort_quad (by omega) (by omega) (by omega)]
    simp


end OMA.KnapsackFourFormula

namespace OMA.KnapsackFour

def W : List ℕ → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | w::ws, n => ∑ i ∈ Finset.range (n/w), W ws (n-w*(i+1))

def delta (P : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | k+1, f, n => delta P k f (n+P) - delta P k f n

private theorem delta_comm (P k : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    delta P (k+1) f n = delta P k (fun x => f (x+P)-f x) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta]
    rw [← ih, ← ih]
    rfl

private theorem delta_congr_pos {P k : ℕ} {f g : ℕ → ℤ}
    (h : ∀ n>0, f n = g n) {n : ℕ} (hn : 0 < n) :
    delta P k f n = delta P k g n := by
  induction k generalizing n with
  | zero => exact h n hn
  | succ k ih =>
    simp only [delta]
    rw [ih (by omega : 0 < n+P), ih hn]

private theorem delta_zero_pos {P k : ℕ} {f : ℕ → ℤ}
    (h : ∀ n>0, f n = 0) {n : ℕ} (hn : 0 < n) :
    delta P k f n = 0 := by
  induction k generalizing n with
  | zero => exact h n hn
  | succ k ih =>
    simp only [delta]
    rw [ih (by omega : 0 < n+P), ih hn]
    norm_num

private theorem delta_shift (P k c : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    delta P k (fun x => f (x+c)) n = delta P k f (n+c) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih]
    rw [show n+P+c = n+c+P by omega]

private theorem delta_sum {α : Type*} (P k : ℕ) (s : Finset α)
    (F : α → ℕ → ℤ) (n : ℕ) :
    delta P k (fun x => ∑ i ∈ s, F i x) n = ∑ i ∈ s, delta P k (F i) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih, Finset.sum_sub_distrib]

private theorem delta_add (P k : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    delta P k (fun x => f x+g x) n = delta P k f n+delta P k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih]
    ring

private theorem delta_sub (P k : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    delta P k (fun x => f x-g x) n = delta P k f n-delta P k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih]
    ring

private theorem W_diff {P w : ℕ} (ws : List ℕ) (hw : 0 < w) (hd : w∣P) (n : ℕ) :
    W (w::ws) (n+P) - W (w::ws) n =
      ∑ i ∈ Finset.range (P/w), W ws (n+(P-w*(i+1))) := by
  obtain ⟨j,rfl⟩ := hd
  have hj : w*j / w = j := by simp [Nat.mul_div_cancel_left, hw]
  rw [hj]
  simp only [W]
  have hn : (n+w*j)/w = j+n/w := by
    rw [Nat.mul_comm w j, Nat.add_mul_div_right _ _ hw, Nat.add_comm]
  rw [hn,Finset.sum_range_add]
  have h1 : (∑ i ∈ Finset.range j, W ws (n+w*j-w*(i+1))) =
      ∑ i ∈ Finset.range j, W ws (n+(w*j-w*(i+1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i+1 ≤ j := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hw' : w*(i+1) ≤ w*j := Nat.mul_le_mul_left _ hi'
    rw [Nat.add_sub_assoc hw']
  have h2 : (∑ i ∈ Finset.range (n/w), W ws (n+w*j-w*(j+i+1))) =
      ∑ i ∈ Finset.range (n/w), W ws (n-w*(i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hg : w*(j+i+1) = w*j+w*(i+1) := by ring
    rw [hg]
    congr 1
    omega
  rw [h1,h2]
  ring

private theorem W_annihilate {P : ℕ} (ws : List ℕ)
    (hp : ∀ w ∈ ws, 0 < w ∧ w∣P) (n : ℕ) (hn : 0 < n) :
    delta P ws.length (W ws) n = 0 := by
  induction ws generalizing n with
  | nil => simp [delta, W, show n≠0 by omega]
  | cons w ws ih =>
    have hw := hp w (by simp)
    have hs : ∀ v ∈ ws, 0 < v ∧ v∣P := fun v hv => hp v (by simp [hv])
    simp only [List.length_cons]
    rw [delta_comm]
    rw [delta_congr_pos (fun x _ => W_diff ws hw.1 hw.2 x) hn]
    rw [delta_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [delta_shift]
    exact ih hs _ (by omega)

private theorem annihilate_raise {P k j : ℕ} {f : ℕ → ℤ} (hk : k ≤ j)
    (h : ∀ n>0, delta P k f n = 0) (n : ℕ) (hn : 0 < n) :
    delta P j f n = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d generalizing n with
  | zero => simpa using h n hn
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [delta]
    rw [ih _ (by omega), ih _ hn]
    norm_num

private theorem W_four (ws : List ℕ) (h : ws.length ≤ 4)
    (hp : ∀ w∈ws, 0 < w ∧ w∣840) (n : ℕ) (hn : 0 < n) :
    delta 840 4 (W ws) n = 0 :=
  annihilate_raise h (fun x hx => W_annihilate ws hp x hx) n hn

def count4 (n : ℕ) : ℤ :=
  W [4,3,2,1] n - W [6,3,1] n - W [6,5,3] n -
  W [5,3,2] n + W [7,3] n - W [5,4,2] n + W [7,4] n -
  W [6,4,2] n + W [8,4] n - W [4,4,2] n + W [6,4] n +
  W [8,2] n - W [10] n + W [8,6] n

theorem count4_annihilate (n : ℕ) (hn : 0 < n) :
    delta 840 4 count4 n = 0 := by
  unfold count4
  simp only [delta_add, delta_sub]
  have h : ∀ ws : List ℕ, ws.length ≤ 4 → (∀ w∈ws, 0 < w ∧ w∣840) →
      delta 840 4 (W ws) n = 0 := fun ws h hp => W_four ws h hp n hn
  rw [h [4,3,2,1] (by decide) (by decide),
    h [6,3,1] (by decide) (by decide), h [6,5,3] (by decide) (by decide),
    h [5,3,2] (by decide) (by decide), h [7,3] (by decide) (by decide),
    h [5,4,2] (by decide) (by decide), h [7,4] (by decide) (by decide),
    h [6,4,2] (by decide) (by decide), h [8,4] (by decide) (by decide),
    h [4,4,2] (by decide) (by decide), h [6,4] (by decide) (by decide),
    h [8,2] (by decide) (by decide), h [10] (by decide) (by decide),
    h [8,6] (by decide) (by decide)]
  norm_num


private theorem W_step {w : ℕ} (ws : List ℕ) (hw : 0 < w) (n : ℕ) :
    W (w::ws) (n+w) = W (w::ws) n + W ws n := by
  have h := W_diff (P:=w) ws hw (dvd_refl w) n
  simp [Nat.div_self hw] at h
  omega

private theorem W_small {w n : ℕ} (ws : List ℕ) (hn : n < w) :
    W (w::ws) n = 0 := by
  simp [W,Nat.div_eq_of_lt hn]

/-- Efficient stride queue: after outputting the head y, enqueue x+y. -/
def queueRow : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => y :: queueRow xs (ys++[x+y])

private theorem queueRow_length (xs q : List ℤ) (hq : 0 < q.length) :
    (queueRow xs q).length = xs.length := by
  induction xs generalizing q with
  | nil => simp [queueRow]
  | cons x xs ih =>
    cases q with
    | nil => simp at hq
    | cons y ys =>
      simp only [queueRow,List.length_cons]
      rw [ih (ys++[x+y]) (by simp)]

private theorem queueRow_get (xs q : List ℤ) (hq : 0 < q.length)
    (i : ℕ) (hi : i < xs.length) :
    (queueRow xs q)[i]! =
      if i < q.length then q[i]! else xs[i-q.length]! + (queueRow xs q)[i-q.length]! := by
  induction xs generalizing q i with
  | nil => simp at hi
  | cons x xs ih =>
    cases q with
    | nil => simp at hq
    | cons y ys =>
      cases i with
      | zero => simp [queueRow,List.getElem!_cons_zero]
      | succ i =>
        have hq' : (ys++[x+y]).length = ys.length+1 := by simp
        have hi' : i < xs.length := by simpa using hi
        have h := ih (ys++[x+y]) (by omega) i hi'
        rw [hq'] at h
        simp only [queueRow,List.getElem!_cons_succ,List.length_cons]
        rw [h]
        by_cases hlt : i < ys.length
        · have hh : i < ys.length+1 := by omega
          simp only [if_pos hh,if_pos (show i+1 < ys.length+1 by omega)]
          rw [getElem!_pos (ys++[x+y]) i (by simp; omega),getElem!_pos ys i hlt]
          exact List.getElem_append_left hlt
        · by_cases heq : i=ys.length
          · subst i
            simp only [if_pos (Nat.lt_succ_self _),if_neg (Nat.lt_irrefl _),Nat.sub_self,
              List.getElem!_cons_zero]
            rw [getElem!_pos (ys++[x+y]) ys.length (by simp),
              List.getElem_append_right (by omega)]
            simp
          · have hbig : ys.length+1 ≤ i := by omega
            simp only [if_neg (show ¬ i < ys.length+1 by omega),
              if_neg (show ¬ i+1 < ys.length+1 by omega)]
            rw [show i+1-(ys.length+1)=(i-(ys.length+1))+1 by omega]
            simp only [List.getElem!_cons_succ,queueRow]

def row (w : ℕ) (prev : List ℤ) : List ℤ :=
  queueRow prev (List.replicate w 0)

def values : List ℕ → ℕ → List ℤ
  | [], N => if N=0 then [] else 1 :: List.replicate (N-1) 0
  | w::ws, N => row w (values ws N)

private theorem values_length (ws : List ℕ) (hp : ∀ w∈ws, 0 < w) (N : ℕ) :
    (values ws N).length=N := by
  induction ws with
  | nil => cases N <;> simp [values]
  | cons w ws ih =>
    have hw := hp w (by simp)
    have hs : ∀ v∈ws, 0 < v := fun v hv=>hp v (by simp [hv])
    simp only [values,row]
    rw [queueRow_length (values ws N) _ (by simpa using hw),ih hs]

private theorem row_correct {w : ℕ} (ws : List ℕ) (hw : 0 < w)
    (prev : List ℤ) (hp : ∀ i < prev.length, prev[i]! = W ws i)
    (i : ℕ) (hi : i < prev.length) :
    (row w prev)[i]! = W (w::ws) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    unfold row
    rw [queueRow_get prev _ (by simpa using hw) i hi]
    simp only [List.length_replicate]
    by_cases hh : i < w
    · rw [if_pos hh,W_small ws hh,getElem!_pos _ _ (by simpa using hh)]
      simp
    · rw [if_neg hh,hp _ (by omega)]
      change W ws (i-w)+(row w prev)[i-w]! = _
      rw [ih (i-w) (by omega) (by omega)]
      have h := W_step ws hw (i-w)
      rw [Nat.sub_add_cancel (by omega : w ≤ i)] at h
      omega

private theorem values_correct (ws : List ℕ) (hp : ∀ w∈ws,0 < w)
    (N i : ℕ) (hi : i < N) : (values ws N)[i]! = W ws i := by
  induction ws generalizing i with
  | nil =>
    have hN : N≠0 := by omega
    simp only [values,if_neg hN,W]
    cases i with
    | zero => simp [List.getElem!_cons_zero]
    | succ i =>
      rw [List.getElem!_cons_succ]
      have hs : i < (List.replicate (N-1) (0:ℤ)).length := by simp; omega
      rw [getElem!_pos (List.replicate (N-1) (0:ℤ)) i hs]
      simp
  | cons w ws ih =>
    have hw := hp w (by simp)
    have hs : ∀ v∈ws,0 < v := fun v hv=>hp v (by simp [hv])
    simp only [values]
    have hlen := values_length ws hs N
    apply row_correct ws hw
    · intro i' hi'; exact ih hs i' (by omega)
    · omega


private def terms : List (Bool × List ℕ) :=
  [(true,[4,3,2,1]),(false,[6,3,1]),(false,[6,5,3]),
   (false,[5,3,2]),(true,[7,3]),(false,[5,4,2]),(true,[7,4]),
   (false,[6,4,2]),(true,[8,4]),(false,[4,4,2]),(true,[6,4]),
   (true,[8,2]),(false,[10]),(true,[8,6])]

private def sumW : List (Bool × List ℕ) → ℕ → ℤ
  | [],_ => 0
  | (sg,ws)::ts,n => if sg then W ws n+sumW ts n else sumW ts n-W ws n

private theorem sumW_terms (n : ℕ) : sumW terms n = count4 n := by
  simp [terms,sumW,count4]
  ring

private def sumTable : List (Bool × List ℕ) → ℕ → List ℤ
  | [],N => List.replicate N 0
  | (sg,ws)::ts,N =>
    if sg then (values ws N).zipWith (·+·) (sumTable ts N)
    else (sumTable ts N).zipWith (·-·) (values ws N)

private theorem sumTable_length (ts : List (Bool × List ℕ))
    (h : ∀ p∈ts, ∀ w∈p.2, 0 < w) (N : ℕ) :
    (sumTable ts N).length=N := by
  induction ts with
  | nil => simp [sumTable]
  | cons p ts ih =>
    obtain ⟨sg,ws⟩ := p
    have hp : ∀ w∈ws, 0 < w := h (sg,ws) (by simp)
    have ht : ∀ p∈ts, ∀ w∈p.2,0 < w := fun p hm=>h p (by simp [hm])
    cases sg <;> simp [sumTable,List.length_zipWith,values_length ws hp N,ih ht]

private theorem zip_get (a b : List ℤ) (f : ℤ → ℤ → ℤ)
    (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (a.zipWith f b)[i]! = f a[i]! b[i]! := by
  have hc : i < (a.zipWith f b).length := by simp [List.length_zipWith]; omega
  rw [getElem!_pos (a.zipWith f b) i hc,getElem!_pos a i ha,getElem!_pos b i hb]
  simp

private theorem sumTable_correct (ts : List (Bool × List ℕ))
    (h : ∀ p∈ts, ∀ w∈p.2,0 < w) (N i : ℕ) (hi : i < N) :
    (sumTable ts N)[i]! = sumW ts i := by
  induction ts with
  | nil =>
    simp only [sumTable,sumW]
    rw [getElem!_pos (List.replicate N (0:ℤ)) i (show i < (List.replicate N (0:ℤ)).length by simpa)]
    simp
  | cons p ts ih =>
    obtain ⟨sg,ws⟩ := p
    have hp : ∀ w∈ws,0 < w := h (sg,ws) (by simp)
    have ht : ∀ p∈ts, ∀ w∈p.2,0 < w := fun p hm=>h p (by simp [hm])
    have hv : i < (values ws N).length := by rw [values_length ws hp]; exact hi
    have hs : i < (sumTable ts N).length := by rw [sumTable_length ts ht]; exact hi
    cases sg <;> simp only [sumTable,sumW,Bool.false_eq_true,if_false,if_true]
    · rw [zip_get _ _ _ i hs hv, ih ht,values_correct ws hp N i hi]
    · rw [zip_get _ _ _ i hv hs, values_correct ws hp N i hi,ih ht]

private theorem table_correct (N i : ℕ) (hi : i < N) :
    (sumTable terms N)[i]! = count4 i := by
  rw [sumTable_correct terms (by decide) N i hi,sumW_terms]

private def goodVals (a b c d : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b-a ∧ 0 ≤ c-2*b+a ∧ 0 ≤ d-3*c+3*b-a)


private def checkRows : ℕ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0,_,_,_,_ => true
  | m+1, a0::a1::a2::as, b0::b1::b2::bs, c0::c1::c2::cs, d0::d1::d2::ds =>
    goodVals (a0-a1) (b0-b1) (c0-c1) (d0-d1) &&
    goodVals (a2-a1) (b2-b1) (c2-c1) (d2-d1) &&
    checkRows m (a2::as) (b2::bs) (c2::cs) (d2::ds)
  | _,_,_,_,_ => false

private theorem checkRows_spec (m : ℕ) (a b c d : List ℤ)
    (h : checkRows m a b c d = true) (i : ℕ) (hi : i < m) :
    goodVals (getElem! a (2*i) - getElem! a (2*i+1)) (getElem! b (2*i) - getElem! b (2*i+1))
      (getElem! c (2*i) - getElem! c (2*i+1)) (getElem! d (2*i) - getElem! d (2*i+1)) = true ∧
    goodVals (getElem! a (2*i+2) - getElem! a (2*i+1)) (getElem! b (2*i+2) - getElem! b (2*i+1))
      (getElem! c (2*i+2) - getElem! c (2*i+1)) (getElem! d (2*i+2) - getElem! d (2*i+1)) = true := by
  induction m generalizing a b c d i with
  | zero => omega
  | succ m ih =>
    rcases a with _ | ⟨a0,a⟩
    · simp [checkRows] at h
    rcases a with _ | ⟨a1,a⟩
    · simp [checkRows] at h
    rcases a with _ | ⟨a2,a⟩
    · simp [checkRows] at h
    rcases b with _ | ⟨b0,b⟩
    · simp [checkRows] at h
    rcases b with _ | ⟨b1,b⟩
    · simp [checkRows] at h
    rcases b with _ | ⟨b2,b⟩
    · simp [checkRows] at h
    rcases c with _ | ⟨c0,c⟩
    · simp [checkRows] at h
    rcases c with _ | ⟨c1,c⟩
    · simp [checkRows] at h
    rcases c with _ | ⟨c2,c⟩
    · simp [checkRows] at h
    rcases d with _ | ⟨d0,d⟩
    · simp [checkRows] at h
    rcases d with _ | ⟨d1,d⟩
    · simp [checkRows] at h
    rcases d with _ | ⟨d2,d⟩
    · simp [checkRows] at h
    simp only [checkRows,Bool.and_eq_true] at h
    have h1 : goodVals (a0-a1) (b0-b1) (c0-c1) (d0-d1) = true := by tauto
    have h2 : goodVals (a2-a1) (b2-b1) (c2-c1) (d2-d1) = true := by tauto
    have hr : checkRows m (a2::a) (b2::b) (c2::c) (d2::d) = true := by tauto
    cases i with
    | zero => simpa [List.getElem!_cons_succ] using And.intro h1 h2
    | succ i =>
      have hh := ih (a2::a) (b2::b) (c2::c) (d2::d) hr i (by omega)
      simpa [Nat.mul_succ,Nat.add_assoc,List.getElem!_cons_succ] using hh

private theorem drop_get (l : List ℤ) (d i : ℕ) :
    (l.drop d)[i]! = l[d+i]! := by
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons,ih,show d+1+i=d+i+1 by omega,List.getElem!_cons_succ]

private def tableCheck (m : ℕ) : Bool :=
  let tab := sumTable terms (2522+2*m)
  checkRows m (tab.drop 1) (tab.drop 841) (tab.drop 1681) (tab.drop 2521)

private theorem tableCheck_spec (m i : ℕ) (h : tableCheck m=true) (hi : i < m) :
    let n := 2*(i+1)
    let down := fun k => count4 (k-1)-count4 k
    let up := fun k => count4 (k+1)-count4 k
    goodVals (down n) (down (n+840)) (down (n+1680)) (down (n+2520)) = true ∧
    goodVals (up n) (up (n+840)) (up (n+1680)) (up (n+2520)) = true := by
  let tab := sumTable terms (2522+2*m)
  have hh : checkRows m (tab.drop 1) (tab.drop 841) (tab.drop 1681) (tab.drop 2521)=true := h
  have hspec := checkRows_spec m _ _ _ _ hh i hi
  simp only [drop_get] at hspec
  have hget : ∀ j < 2522+2*m, tab[j]! = count4 j := fun j hj => table_correct _ _ hj
  simp only [hget _ (by omega : 1+2*i < 2522+2*m),
    hget _ (by omega : 1+(2*i+1) < 2522+2*m),
    hget _ (by omega : 1+(2*i+2) < 2522+2*m),
    hget _ (by omega : 841+2*i < 2522+2*m),
    hget _ (by omega : 841+(2*i+1) < 2522+2*m),
    hget _ (by omega : 841+(2*i+2) < 2522+2*m),
    hget _ (by omega : 1681+2*i < 2522+2*m),
    hget _ (by omega : 1681+(2*i+1) < 2522+2*m),
    hget _ (by omega : 1681+(2*i+2) < 2522+2*m),
    hget _ (by omega : 2521+2*i < 2522+2*m),
    hget _ (by omega : 2521+(2*i+1) < 2522+2*m),
    hget _ (by omega : 2521+(2*i+2) < 2522+2*m)] at hspec
  dsimp only
  simpa only [show 1+2*i=(2*(i+1))-1 by omega,
    show 1+(2*i+1)=(2*(i+1)) by omega,
    show 1+(2*i+2)=(2*(i+1))+1 by omega,
    show 841+2*i=(2*(i+1)+840)-1 by omega,
    show 841+(2*i+1)=(2*(i+1)+840) by omega,
    show 841+(2*i+2)=(2*(i+1)+840)+1 by omega,
    show 1681+2*i=(2*(i+1)+1680)-1 by omega,
    show 1681+(2*i+1)=(2*(i+1)+1680) by omega,
    show 1681+(2*i+2)=(2*(i+1)+1680)+1 by omega,
    show 2521+2*i=(2*(i+1)+2520)-1 by omega,
    show 2521+(2*i+1)=(2*(i+1)+2520) by omega,
    show 2521+(2*i+2)=(2*(i+1)+2520)+1 by omega] using hspec

private def upDiff (n : ℕ) : ℤ := count4 (n+1) - count4 n
private def downDiff (n : ℕ) : ℤ := count4 (n-1) - count4 n

private theorem upDiff_annihilate (n : ℕ) (hn : 0 < n) :
    delta 840 4 upDiff n = 0 := by
  unfold upDiff
  rw [delta_sub,delta_shift,count4_annihilate _ (by omega),count4_annihilate _ hn]
  norm_num

private theorem delta_shift_minus (P k : ℕ) (f : ℕ→ℤ) (n : ℕ) (hn:0 < n) :
    delta P k (fun x=>f (x-1)) n = delta P k f (n-1) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta]
    rw [ih (n+P) (by omega),ih n hn,show n+P-1=n-1+P by omega]

private theorem downDiff_annihilate (n : ℕ) (hn : 1 < n) :
    delta 840 4 downDiff n = 0 := by
  unfold downDiff
  rw [delta_sub,delta_shift_minus _ _ _ _ (by omega),
    count4_annihilate _ (by omega),count4_annihilate _ (by omega)]
  norm_num

private theorem good_initial {f : ℕ→ℤ} {n : ℕ}
    (h : goodVals (f n) (f (n+840)) (f (n+1680)) (f (n+2520)) = true) :
    ∀ j < 4, 0 ≤ delta 840 j f n := by
  simp [goodVals] at h
  intro j hj
  interval_cases j <;> simp [delta,Nat.add_assoc] <;> omega

private theorem propagate (f : ℕ→ℤ) {n : ℕ} (hn : 1 < n)
    (ha : ∀ n>1, delta 840 4 f n=0) (h0 : ∀ j < 4,0 ≤ delta 840 j f n) :
    ∀ t : ℕ, 0 ≤ f (n+840*t) := by
  have ht : ∀ t j, j < 4 → 0 ≤ delta 840 j f (n+840*t) := by
    intro t
    induction t with
    | zero => simpa
    | succ t ih =>
      intro j hj
      have hcur := ih j hj
      have hnext : 0 ≤ delta 840 (j+1) f (n+840*t) := by
        by_cases hb:j+1 < 4
        · exact ih (j+1) hb
        · rw [show j+1=4 by omega,ha _ (by omega)]
      simp only [delta] at hnext
      rw [show n+840*(t+1)=n+840*t+840 by omega]
      omega
  intro t
  exact ht t 0 (by decide)


theorem count4_from_certificate (hc : tableCheck 420=true) (n : ℕ) (hn : 0 < n) (he : Even n) :
    count4 n ≤ count4 (n-1) ∧ count4 n ≤ count4 (n+1) := by
  obtain ⟨m,hm⟩ := he
  let i := (m-1)%420
  let t := (m-1)/420
  have hmod : i+420*t=m-1 := Nat.mod_add_div (m-1) 420
  have hi : i < 420 := Nat.mod_lt _ (by decide)
  have hN : 2*(i+1)+840*t=n := by omega
  have hv := tableCheck_spec 420 i hc hi
  dsimp only at hv
  have hdown : ∀ j < 4, 0 ≤ delta 840 j downDiff (2*(i+1)) := by
    apply good_initial
    simpa [downDiff] using hv.1
  have hup : ∀ j < 4, 0 ≤ delta 840 j upDiff (2*(i+1)) := by
    apply good_initial
    simpa [upDiff] using hv.2
  have hD := propagate downDiff (by omega : 1 < 2*(i+1)) downDiff_annihilate hdown t
  have hU := propagate upDiff (by omega : 1 < 2*(i+1))
    (fun k hk=>upDiff_annihilate k (by omega)) hup t
  rw [hN] at hD hU
  unfold downDiff at hD
  unfold upDiff at hU
  omega


/- Kernel evaluation of this finite Boolean certificate is the next check.
   It is deliberately not asserted until compilation succeeds. -/

end OMA.KnapsackFour


namespace OMA.KnapsackFour

private theorem formula_W_eq (ws : List ℕ) (n : ℕ) :
    OMA.KnapsackFourFormula.W ws n = W ws n := by
  induction ws generalizing n with
  | nil => simp [OMA.KnapsackFourFormula.W,W]
  | cons w ws ih => simp [OMA.KnapsackFourFormula.W,W,ih]

theorem parts4_exact (n : ℕ) :
    ((OMA.KnapsackFourFormula.parts4 n).card : ℤ) = count4 n := by
  rw [OMA.KnapsackFourFormula.parts4_gap_count,OMA.KnapsackFourFormula.countGap_formula]
  simp [count4,formula_W_eq]

theorem four_part_from_certificate (hc : tableCheck 420 = true) :
    let b4 := fun n : ℕ =>
      (((Finset.Icc 1 n).powerset.filter (fun s =>
        s.sum id = n ∧
        ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
          (fun s => s.card = 4)).card
    ∀ n : ℕ, 0 < n → Even n → b4 n ≤ b4 (n-1) ∧ b4 n ≤ b4 (n+1) := by
  intro b4 n hn he
  have hp (m : ℕ) : (b4 m : ℤ) = count4 m := by
    simpa [b4,OMA.KnapsackFourFormula.parts4,OMA.KnapsackFourFormula.Good] using parts4_exact m
  have h := count4_from_certificate hc n hn he
  rw [← hp n,← hp (n-1),← hp (n+1)] at h
  exact_mod_cast h


set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem full_certificate : tableCheck 420 = true := by decide +kernel

theorem four_part_comparison :
    let b4 := fun n : ℕ =>
      (((Finset.Icc 1 n).powerset.filter (fun s =>
        s.sum id = n ∧
        ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
          (fun s => s.card = 4)).card
    ∀ n : ℕ, 0 < n → Even n → b4 n ≤ b4 (n-1) ∧ b4 n ≤ b4 (n+1) := four_part_from_certificate full_certificate


end OMA.KnapsackFour

theorem OMA.solution : OMA.R_oeis_a275972_R1.H1 := OMA.KnapsackFour.four_part_comparison
