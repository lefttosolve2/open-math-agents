import OMAStatements.S_mo_312529
import Mathlib

/-!
# A multiplicity bound for Alexander collisions by crossing number

Remove from the large ball every type obtained by adding the Conway
summand to a type in the small ball. Each polynomial survives, as seen by
minimizing the number of summands in its fiber. For multiplicity, attach
all pairs of the two unit-polynomial summands, with a budget of m primes.
Their two multiplicities recover the pair even if the starting knot
already had factors of those types. The final estimate telescopes log
ball sizes, charging only the last 11m terms.
-/

namespace AlexanderCount
open OMA.S_mo_312529 Finset
noncomputable section
variable {P : Type} (T : Table P)

lemma inside {n k : ℕ} (h : n ≤ k) : T.ball n ⊆ T.ball k := by
  intro x hx
  exact (T.mem x k).mpr (((T.mem x n).mp hx).trans h)

lemma joined (x y : Multiset P) : alex T (x+y) = alex T x * alex T y := by
  simp [alex]

lemma deficit (n : ℕ) : values T (n+11) + size T n ≤ size T (n+11) := by
  classical
  let S := T.ball (n+11)
  let f := fun x : Multiset P => x + {T.a}
  let F := (T.ball n).image f
  have hf : Function.Injective f := fun _ _ e => add_right_cancel e
  have sub : F ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (T.mem _ _).mpr ((T.subadd y {T.a}).trans
      (Nat.add_le_add ((T.mem _ _).mp hy) T.cheapA))
  have cover : S.image (alex T) ⊆ (S \ F).image (alex T) := by
    intro z hz
    obtain ⟨x,hx,ex⟩ := mem_image.mp hz
    obtain ⟨y,hy,hm⟩ := exists_min_image (S.filter (fun v => alex T v = z))
      Multiset.card ⟨x,mem_filter.mpr ⟨hx,ex⟩⟩
    obtain ⟨ys,ey⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨ys,?_⟩,ey⟩
    intro yf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp yf
    have val : alex T u = z := by
      simpa [f,alex,T.unitA] using ey
    have lt := hm u (mem_filter.mpr ⟨inside T (Nat.le_add_right n 11) hu,val⟩)
    simp [f] at lt
  have less : values T (n+11) ≤ (S \ F).card := (card_le_card cover).trans card_image_le
  have eqF : F.card = size T n := card_image_of_injective _ hf
  rw [← eqF]
  exact (Nat.add_le_add_right less _).trans_eq (card_sdiff_add_card_eq_card sub)

end
end AlexanderCount

namespace AlexanderCount
open OMA.S_mo_312529 Finset
noncomputable section
variable {P : Type} (T : Table P)

abbrev Index := Σ _ : ℕ, ℕ
def tri (m : ℕ) : Finset Index := (range (m+1)).sigma fun i => range (i+1)

lemma count_tri (m : ℕ) : 2 * (tri m).card = (m+1)*(m+2) := by
  unfold tri
  rw [card_sigma]
  simp only [card_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

def attachPair (x : Multiset P) (i : Index) :=
  x + i.2 • ({T.a} : Multiset P) + (i.1-i.2) • ({T.b} : Multiset P)

lemma recovery (x : Multiset P) (m : ℕ) :
    Set.InjOn (attachPair T x) (tri m : Set Index) := by
  classical
  rintro ⟨i,j⟩ u ⟨k,l⟩ v e
  have A := congrArg (Multiset.count T.a) e
  have B := congrArg (Multiset.count T.b) e
  simp [attachPair,Multiset.count_nsmul,T.distinct,T.distinct.symm] at A B
  simp [tri] at u v
  have h : i = k := by omega
  subst i
  subst j
  rfl

lemma iterate {a : P} (hc : T.cost {a} ≤ 11) (hu : T.delta a = 1) (i : ℕ) :
    T.cost (i • ({a} : Multiset P)) ≤ 11*i ∧ alex T (i • ({a} : Multiset P)) = 1 := by
  induction i with
  | zero => simp [alex,T.zero_cost]
  | succ i ih =>
    rw [succ_nsmul,joined,ih.2]
    refine ⟨?_,by simp [alex,hu]⟩
    exact (T.subadd _ _).trans (by rw [Nat.mul_succ];exact Nat.add_le_add ih.1 hc)

lemma tower {x : Multiset P} {n m : ℕ} (hx : x ∈ T.ball n) :
    (m+1)*(m+2) ≤ 2 * copies T (n+11*m) x := by
  rw [←count_tri]
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn _ _ (recovery T x m)
  rintro ⟨i,j⟩ h
  simp [tri] at h
  have a := iterate T T.cheapA T.unitA j
  have b := iterate T T.cheapB T.unitB (i-j)
  apply mem_filter.mpr
  constructor
  · apply (T.mem _ _).mpr
    apply (T.subadd _ _).trans
    apply (Nat.add_le_add (T.subadd _ _) b.1).trans
    have u := (T.mem _ _).mp hx
    dsimp only
    omega
  · simp only [attachPair,joined,a.2,b.2,mul_one]

lemma many (m n : ℕ) : size T n ≤ crowded T m (n+11*m) := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨inside T (Nat.le_add_right _ _) hx,tower T hx⟩

end
end AlexanderCount

namespace AlexanderCount
open OMA.S_mo_312529 Finset Real
noncomputable section
variable {P : Type} (T : Table P)

lemma pos (n : ℕ) : 0 < size T n := by
  apply card_pos.mpr
  exact ⟨0,(T.mem _ _).mpr (by rw [T.zero_cost];omega)⟩

lemma interval (m i : ℕ) : 0 < ratio T m (i+11*m) ∧ ratio T m (i+11*m) ≤ 1 := by
  have c := (pos T i).trans_le (many T m i)
  have h := pos T (i+11*m)
  have o : crowded T m (i+11*m) ≤ size T (i+11*m) := card_le_card (filter_subset _ _)
  unfold ratio
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast o)⟩

lemma total (m N : ℕ) :
    (∑ i ∈ range N, -log (ratio T m (i+11*m))) ≤
      (11*m : ℕ) * log (size T (N+11*m)) := by
  let k := 11*m
  let f := fun i => log (size T i)
  have h : Monotone f := by
    intro i j hij
    have a : size T i ≤ size T j := card_le_card (inside T hij)
    have c := pos T i
    exact log_le_log (by positivity) (by exact_mod_cast a)
  calc
    _ ≤ ∑ i ∈ range N, (f (i+k) - f i) := by
      apply sum_le_sum
      intro i _
      have c := pos T i
      have w := pos T (i+11*m)
      have a := many T m i
      have z := c.trans_le a
      have v := log_le_log (Nat.cast_pos.mpr c) (Nat.cast_le (α:=ℝ) |>.mpr a)
      unfold ratio
      rw [log_div (by positivity) (by positivity)]
      unfold f k
      linarith
    _ = ∑ i ∈ range k, f (N+i) - ∑ i ∈ range k, f i := by
      rw [sum_sub_distrib]
      have b := sum_range_add f k N
      rw [Nat.add_comm k N,sum_range_add] at b
      simp_rw [Nat.add_comm k] at b
      linarith
    _ ≤ ∑ _i ∈ range k, f (N+k) := by
      refine (sub_le_self _ (sum_nonneg fun i _ => log_nonneg ?_)).trans ?_
      · exact_mod_cast pos T i
      exact sum_le_sum fun i hi => h (Nat.add_le_add_left (mem_range.mp hi).le N)
    _ = _ := by simp [f,k]

lemma tail (m N : ℕ) (b : ℝ) :
    (rare T m N b : ℝ) * b ≤ ∑ i ∈ range N, -log (ratio T m (i+11*m)) := by
  let S := (range N).filter fun i => ratio T m (i+11*m) ≤ exp (-b)
  calc
    _ = ∑ _i ∈ S, b := by simp [rare,S]
    _ ≤ ∑ i ∈ S, -log (ratio T m (i+11*m)) := by
      apply sum_le_sum
      intro i hi
      have v := log_le_log (interval T m i).1 (mem_filter.mp hi).2
      rw [log_exp] at v
      linarith
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      exact neg_nonneg.mpr (log_nonpos (interval T m i).1.le (interval T m i).2)

end
end AlexanderCount

theorem OMA.solution : type_of% @OMA.S_mo_312529.main := by
  intro P T
  exact ⟨AlexanderCount.deficit T,AlexanderCount.many T,fun m N =>
    ⟨AlexanderCount.total T m N,fun b _ =>
      (AlexanderCount.tail T m N b).trans (AlexanderCount.total T m N)⟩⟩
