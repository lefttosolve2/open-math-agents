import OMAReductions.R_Erdos338_erdos_338_variants_triangular_R1
import Mathlib

-- Step Erdos338.erdos_338.variants.triangular.R1.H1: hypothesis H1 of reduction Erdos338.erdos_338.variants.triangular.R1
-- adapted from proofs/Erdos338.erdos_338.variants.triangular.lean by @PrimordialAA
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/Erdos338.erdos_338.variants.triangular.lean of this repository (credit line there: none; author per its git history on main),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent and its inlined
-- copy of the reduction namespace OMA.R_Erdos338_erdos_338_variants_triangular_R1 is renamed
-- OMA.q92 (it would clash with the imported module of that reduction).
-- This step follows from that theorem: the parent proof establishes R1.H1 (Schinzel's restricted order 3) through its sub-reduction chain, which is reused verbatim.
/-! Complete standalone proof of Erdos338.erdos_338.variants.triangular (Schinzel 1954: triangular numbers have basis order 3 and restricted order 3), assembled and deduplicated from the verified R1 reduction tree and leaf proofs on main, with Legendre three-square theorem from proofs/oeis-a260625.R1.H1.lean. -/
section
namespace OMA.q92
open Erdos338
def H1:Prop :=
  HasRestrictedOrder (Set.range fun k : ℕ ↦ k*(k+1)/2) 3
def H2:Prop :=
  ¬ HasOrder (Set.range fun k : ℕ ↦ k*(k+1)/2) 2
lemma hasOrder_of_hasRestrictedOrder {A:Set ℕ} {t : ℕ} (h:HasRestrictedOrder A t) :
    HasOrder A t:=by
  unfold HasRestrictedOrder HasOrder at *
  filter_upwards [h] with m ⟨S,hS,hc,hs⟩
  exact ⟨S.val,hS,hc,by rw [← hs,Finset.sum_eq_multiset_sum,Multiset.map_id']⟩
lemma hasOrder_mono {A:Set ℕ} {h h' : ℕ} (H:HasOrder A h) (hh:h≤ h') :
    HasOrder A h':=by
  unfold HasOrder at *
  filter_upwards [H] with m ⟨S,hS,hc,hs⟩
  exact ⟨S,hS,hc.trans hh,hs⟩
theorem main:H1→ H2→ type_of% @Erdos338.erdos_338.variants.triangular:=by
  intro h1 h2
  constructor
  · unfold basisOrder
    apply le_antisymm (iInf₂_le 3 (hasOrder_of_hasRestrictedOrder h1))
    refine le_iInf₂ fun t ht => ?_
    by_contra hlt
    have:t≤ 2:=by
      have:(t : ℕ∞)< 3:=lt_of_not_ge hlt
      have:t< 3:=by exact_mod_cast this
      omega
    exact h2 (hasOrder_mono ht this)
  · unfold restrictedOrder
    apply le_antisymm (iInf₂_le 3 h1)
    refine le_iInf₂ fun t ht => ?_
    by_contra hlt
    have:t≤ 2:=by
      have:(t : ℕ∞)< 3:=lt_of_not_ge hlt
      have:t< 3:=by exact_mod_cast this
      omega
    exact h2 (hasOrder_mono (hasOrder_of_hasRestrictedOrder ht) this)
end OMA.q92
end
section
namespace OMA.q64
open Filter Finset
def H1:Prop:=∀ᶠ m : ℕ in atTop,
  let N:=8*m+3
  3*N.sqrt.sqrt< (((range (N+1)) ×ˢ ((range (N+1)) ×ˢ (range (N+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=N)).card
def H2:Prop:=∀ᶠ m : ℕ in atTop,
  let N:=8*m+3
  (((range (N+1)) ×ˢ (range (N+1))).filter (fun v : ℕ × ℕ => v.1^2+2*v.2^2=N)).card≤ N.sqrt.sqrt
theorem distinct_rep {N : ℕ} (h:3*(((range (N+1)) ×ˢ (range (N+1))).filter (fun v : ℕ × ℕ => v.1^2+2*v.2^2=N)).card< (((range (N+1)) ×ˢ ((range (N+1)) ×ˢ (range (N+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=N)).card) :
    ∃ a b c : ℕ,a≠b∧a≠c∧b≠c∧a^2+b^2+c^2=N:=by
  classical
  by_contra! bad
  let P:=(((range (N+1)) ×ˢ (range (N+1))).filter (fun v : ℕ × ℕ => v.1^2+2*v.2^2=N))
  let T:=(((range (N+1)) ×ˢ ((range (N+1)) ×ˢ (range (N+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=N))
  let A:=P.image (fun v=>(v.1,v.2,v.2))
  let B:=P.image (fun v=>(v.2,v.1,v.2))
  let C:=P.image (fun v=>(v.2,v.2,v.1))
  have sub:T⊆A∪B∪C:=by
    rintro ⟨x,y,z⟩ hv
    simp only [T,mem_filter,mem_product,mem_range] at hv
    obtain ⟨⟨hx,hy,hz⟩,he⟩ := hv
    by_cases hxy:x=y
    · subst y
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨(z,x),?_,rfl⟩
      simp only [P,mem_filter,mem_product,mem_range]
      exact ⟨⟨hz,hx⟩,by nlinarith⟩
    by_cases hxz:x=z
    · subst z
      apply mem_union_left
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨(y,x),?_,rfl⟩
      simp only [P,mem_filter,mem_product,mem_range]
      exact ⟨⟨hy,hx⟩,by nlinarith⟩
    have hyz:y=z:=by by_contra hyz; exact bad x y z hxy hxz hyz he
    subst z
    apply mem_union_left
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨(x,y),?_,rfl⟩
    simp only [P,mem_filter,mem_product,mem_range]
    exact ⟨⟨hx,hy⟩,by nlinarith⟩
  have hA:A.card≤ P.card:=card_image_le
  have hB:B.card≤ P.card:=card_image_le
  have hC:C.card≤ P.card:=card_image_le
  have hAB:=card_union_le A B
  have hABC:=card_union_le (A∪B) C
  have hc:=card_le_card sub
  change 3*P.card< T.card at h
  omega
lemma odd_square {u : ℕ} (hu:u%2=1) :
    8*(u/2*(u/2+1)/2)+1=u^2:=by
  have ht:=Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (u/2))
  have h:u=2*(u/2)+1:=by omega
  calc 8*(u/2*(u/2+1)/2)+1=(2*(u/2)+1)^2:=by nlinarith
    _ =u^2:=by rw [← h]
lemma odd_coords {a b c m : ℕ} (he:a^2+b^2+c^2=8*m+3) :
    a%2=1∧b%2=1∧c%2=1:=by
  have hr:((a%8)^2+(b%8)^2+(c%8)^2)%8=3:=by
    calc
      _ =(a^2+b^2+c^2)%8:=by
        have ha:a%8 ≡ a [MOD 8]:=Nat.mod_modEq _ _
        have hb:b%8 ≡ b [MOD 8]:=Nat.mod_modEq _ _
        have hc:c%8 ≡ c [MOD 8]:=Nat.mod_modEq _ _
        exact ((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)
      _ =3:=by rw [he]; omega
  have check:∀ x y z:Fin 8,(x.val^2+y.val^2+z.val^2)%8=3 →
      x.val%2=1∧y.val%2=1∧z.val%2=1:=by decide
  have hh:=check ⟨a%8,Nat.mod_lt _ (by decide)⟩
    ⟨b%8,Nat.mod_lt _ (by decide)⟩ ⟨c%8,Nat.mod_lt _ (by decide)⟩ hr
  dsimp at hh
  omega
theorem main:H1→ H2→ OMA.q92.H1:=by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  change ∀ᶠ m : ℕ in atTop,∃ S:Finset ℕ,_ ∧_ ∧_
  filter_upwards [h₁,h₂] with m hl hu
  dsimp only at hl hu
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := distinct_rep ((Nat.mul_le_mul_left 3 hu).trans_lt hl)
  obtain ⟨ha,hb,hc⟩ := odd_coords he
  have ea:=odd_square ha
  have eb:=odd_square hb
  have ec:=odd_square hc
  let tri (j : ℕ):=j*(j+1)/2
  have ne {x y : ℕ} (hx:x%2=1) (hy:y%2=1) (hxy:x≠y) :
      tri (x/2)≠tri (y/2):=by
    intro h
    have ex:8*tri (x/2)+1=x^2:=odd_square hx
    have ey:8*tri (y/2)+1=y^2:=odd_square hy
    have eq:x^2=y^2:=by rw [← ex,← ey,h]
    exact hxy (Nat.pow_left_injective (by decide:2≠0) eq)
  have nab:=ne ha hb hab
  have nac:=ne ha hc hac
  have nbc:=ne hb hc hbc
  refine ⟨{tri (a/2),tri (b/2),tri (c/2)},?_,?_,?_⟩
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · simp [nab,nac,nbc]
  · simp [nab,nac,nbc]
    dsimp [tri]
    omega
end OMA.q64
end
section
namespace OMA.q63
open Filter Finset
def H1:Prop:=∀ᶠ m : ℕ in atTop,
  let N:=8*m+3
  ((N : ℝ)^(3/10 : ℝ))< ((((range (N+1)) ×ˢ ((range (N+1)) ×ˢ (range (N+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=N)).card : ℝ)
def H2:Prop:=∀ᶠ m : ℕ in atTop,
  let N:=8*m+3
  (3*N.sqrt.sqrt : ℝ)< (N : ℝ)^(3/10 : ℝ)
theorem main:H1→ H2→ OMA.q64.H1:=by
  intro hdeep hcomp
  unfold H1 at hdeep
  unfold H2 at hcomp
  unfold OMA.q64.H1
  filter_upwards [hdeep,hcomp] with m hd hc
  dsimp only at hd hc ⊢
  exact_mod_cast hc.trans hd
end OMA.q63
end
section
namespace OMA.q48
open Filter Finset Real
private lemma square_mod {t : ℕ} (ht:t%2=1):t^2%8=1:=by
  have h:=Nat.mod_lt t (by decide:0< 8)
  have e:=Nat.pow_mod t 2 8
  interval_cases h':t%8<;>simp_all<;>omega
private lemma split_mod {t s : ℕ} (h:(t^2*s)%8=3):t%2=1∧s%8=3:=by
  have ht:t%2=1:=by
    by_contra hn
    have e:t%2=0:=by omega
    have h':(t^2*s)%2=0:=by simp [pow_two,Nat.mul_mod,e]
    omega
  refine ⟨ht,?_⟩
  rwa [Nat.mul_mod,square_mod ht,one_mul,Nat.mod_mod] at h
private lemma square_growth (R : ℕ → ℕ)
    (hb:∀ p n : ℕ,p.Prime→ p%2=1→ n%8=3→ ¬p^2∣n→ p*R n≤ R (p^2*n))
    (hr:∀ p n : ℕ,p.Prime→ p%2=1→ n%8=3 →
      (p+1)*R (p^2*n)≤ R (p^4*n)+p*R n)
    {s : ℕ} (hs:s%8=3):∀ t : ℕ,t%2=1→ t*R s≤ R (t^2*s):=by
  have step (p : ℕ) (hp:p.Prime) (ho:p%2=1):∀ n : ℕ,n%8=3→ p*R n≤ R (p^2*n):=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hd:p^2∣n
      · obtain ⟨m,rfl⟩ := hd
        have hm:=(split_mod hn).2
        have hmpos:0< m:=by omega
        have hpp:=hp.two_le
        have hlt:m< p^2*m:=by nlinarith [Nat.mul_self_le_mul_self hpp,Nat.mul_le_mul_right m (Nat.mul_self_le_mul_self hpp)]
        have hprev:=ih m hlt hm
        have hrec:=hr p m hp ho hm
        rw [show p^2*(p^2*m)=p^4*m by ring]
        nlinarith only [hprev,hrec]
      · exact hb p n hp ho hn hd
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases ht1:t=1
    · simp [ht1]
    have htp:0<t:=by omega
    let p:=t.minFac
    have hp:p.Prime:=Nat.minFac_prime ht1
    obtain ⟨u,he⟩ := Nat.minFac_dvd t
    change t=p*u at he
    have hpu:=Nat.mul_mod p u 2
    have ho:p%2=1:=by
      by_contra h
      have hz:p%2=0:=by omega
      rw [he,hpu] at ht
      simp [hz] at ht
    have hu:u%2=1:=by
      by_contra h
      have hz:u%2=0:=by omega
      rw [he,hpu] at ht
      simp [hz] at ht
    have hut:u<t:=by have:=hp.two_le; obtain rfl | hupos:=Nat.eq_zero_or_pos u<;>nlinarith
    have hmod:(u^2*s)%8=3:=by rw [Nat.mul_mod,square_mod hu,one_mul,Nat.mod_mod,hs]
    calc
      t*R s=p*(u*R s):=by rw [he,Nat.mul_assoc]
      _ ≤ p*R (u^2*s):=Nat.mul_le_mul_left p (ih u hut hu)
      _ ≤ R (p^2*(u^2*s)):=step p hp ho _ hmod
      _ =R (t^2*s):=by rw [he]; congr 1; ring
def H1:Prop :=
  let B:=fun s : ℕ => (((range (s+1)) ×ˢ ((range (s+1)) ×ˢ (range (s+1)))).filter (fun v : ℕ × ℕ × ℕ => 0< v.1∧v.2.1≤ v.1∧v.1≤ v.2.2∧4*v.1*v.2.2=s+v.2.1^2)).card
  ∃ C : ℝ,0< C∧∀ s : ℕ,0< s→ Squarefree s→ s%8=3 →
    C*(s : ℝ)^(3/8 : ℝ)≤ B s
def H2:Prop :=
  let B:=fun s : ℕ => (((range (s+1)) ×ˢ ((range (s+1)) ×ˢ (range (s+1)))).filter (fun v : ℕ × ℕ × ℕ => 0< v.1∧v.2.1≤ v.1∧v.1≤ v.2.2∧4*v.1*v.2.2=s+v.2.1^2)).card
  let R:=fun n : ℕ => (((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=n)).card
  ∀ s : ℕ,0< s→ Squarefree s→ s%8=3→ B s≤ R s
def H3:Prop :=
  let R:=fun n : ℕ => (((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=n)).card
  ∀ p n : ℕ,p.Prime→ p%2=1→ n%8=3→ ¬ p^2∣n →
    p*R n≤ R (p^2*n)
def H4:Prop :=
  let R:=fun n : ℕ => (((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=n)).card
  ∀ p n : ℕ,p.Prime→ p%2=1→ n%8=3 →
    (p+1)*R (p^2*n)≤ R (p^4*n)+p*R n
theorem main:H1→ H2→ H3→ H4→ OMA.q63.H1:=by
  intro h1 h2 h3 h4
  let R:=fun n : ℕ => (((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter (fun v : ℕ × ℕ × ℕ => v.1^2+v.2.1^2+v.2.2^2=n)).card
  let B:=fun s : ℕ => (((range (s+1)) ×ˢ ((range (s+1)) ×ˢ (range (s+1)))).filter (fun v : ℕ × ℕ × ℕ => 0< v.1∧v.2.1≤ v.1∧v.1≤ v.2.2∧4*v.1*v.2.2=s+v.2.1^2)).card
  obtain ⟨C,hC,hB⟩ := h1
  change ∀ s : ℕ,0<s→ Squarefree s→ s%8=3→ C*(s:ℝ)^(3/8:ℝ)≤ B s at hB
  change ∀ s : ℕ,0<s→ Squarefree s→ s%8=3→ B s≤ R s at h2
  have hlim:Tendsto (fun m : ℕ => (((8*m+3 : ℕ) : ℝ))^(3/40:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m : ℕ => show m≤ 8*m+3 by omega) tendsto_id))
  filter_upwards [hlim.eventually_gt_atTop (1/C)] with m hm
  let N:=8*m+3
  change (N:ℝ)^(3/10:ℝ)< (R N:ℝ)
  have hn:0<N:=by dsimp [N]; omega
  have hn8:N%8=3:=by dsimp [N]; omega
  obtain ⟨s,t,hs,ht,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hmod:=split_mod (he ▸ hn8:(t^2*s)%8=3)
  have hR:t*R s≤ R N:=he ▸ square_growth R h3 h4 hmod.2 t hmod.1
  have hsR:=(hB s hs hsq hmod.2).trans (Nat.cast_le.mpr (h2 s hs hsq hmod.2))
  have ht':(1:ℝ)≤ t:=by exact_mod_cast ht
  have hsplit:(N:ℝ)^(3/8:ℝ)≤ (t:ℝ)*(s:ℝ)^(3/8:ℝ):=by
    rw [← he,Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (t:ℝ) 2,← Real.rpow_mul (by positivity)]
    gcongr
    simpa only [Nat.cast_ofNat,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht' (show (2:ℝ)*(3/8)≤ 1 by norm_num)
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  change 1/C< (N:ℝ)^(3/40:ℝ) at hm
  have hc:=(div_lt_iff₀ hC).mp hm
  calc
    (N:ℝ)^(3/10:ℝ)=(N:ℝ)^(3/10:ℝ)*1:=by ring
    _ < (N:ℝ)^(3/10:ℝ)*((N:ℝ)^(3/40:ℝ)*C):=mul_lt_mul_of_pos_left hc (Real.rpow_pos_of_pos hn' _)
    _ =C*(N:ℝ)^(3/8:ℝ):=by rw [← mul_assoc,← Real.rpow_add hn']; norm_num; ring
    _ ≤ C*((t:ℝ)*(s:ℝ)^(3/8:ℝ)):=mul_le_mul_of_nonneg_left hsplit hC.le
    _ =(t:ℝ)*(C*(s:ℝ)^(3/8:ℝ)):=by ring
    _ ≤ (t:ℝ)*(R s:ℝ):=mul_le_mul_of_nonneg_left hsR (by positivity)
    _ ≤ (R N:ℝ):=by exact_mod_cast hR
end OMA.q48
end
section
namespace OMA.q77
open Finset Real Filter
open scoped Topology
private lemma signs (s:ℕ) (hs:0<s) :
    let A:={v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1∧v.1≤v.2.2∧4*v.1*v.2.2=(s:ℤ)+v.2.1^2}
    let B:=(((range (s+1)) ×ˢ ((range (s+1)) ×ˢ (range (s+1)))).filter
      (fun v : ℕ×ℕ×ℕ => 0<v.1∧v.2.1≤v.1∧v.1≤v.2.2∧4*v.1*v.2.2=s+v.2.1^2))
    A.ncard≤ 2*B.card:=by
  classical
  intro A B
  let f (v:ℤ×ℤ×ℤ):Bool×(ℕ×ℕ×ℕ):=(decide (v.2.1<0),v.1.toNat,v.2.1.natAbs,v.2.2.toNat)
  have sub:∀ v∈A,f v∈ ((univ:Finset Bool) ×ˢ B):=by
    rintro ⟨a,b,c⟩ ⟨ap,ba,ac,eq⟩
    change 0<a at ap
    change |b|≤a at ba
    change a≤c at ac
    change 4*a*c=(s:ℤ)+b^2 at eq
    have cp:0<c:=ap.trans_le ac
    have bb:b^2≤ a^2:=by nlinarith [mul_self_le_mul_self (abs_nonneg b) ba,sq_abs b]
    have A:a^2≤a*c:=by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr ac)]
    have cS:c≤ (s:ℤ):=by nlinarith [mul_nonneg (show 0≤a-1 by omega) cp.le]
    have aa:=Int.toNat_of_nonneg ap.le
    have cc:=Int.toNat_of_nonneg cp.le
    have ab:=Int.natCast_natAbs b
    change (decide (b<0),a.toNat,b.natAbs,c.toNat)∈(univ:Finset Bool) ×ˢ B
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩,?_,?_,?_,?_⟩⟩
    · change a.toNat<s+1; omega
    · change b.natAbs<s+1; omega
    · change c.toNat<s+1; omega
    · change 0<a.toNat; omega
    · change b.natAbs≤a.toNat; omega
    · change a.toNat≤c.toNat; omega
    · change 4*a.toNat*c.toNat=s+b.natAbs^2
      exact_mod_cast (show (4:ℤ)*(a.toNat:ℤ)*(c.toNat:ℤ)=(s:ℤ)+(b.natAbs:ℤ)^2 by rw [aa,cc,ab,sq_abs,eq])
  have inj:Set.InjOn f A:=by
    rintro ⟨a,b,c⟩ ⟨ha,_,hc,_⟩ ⟨x,y,z⟩ ⟨hx,_,hz,_⟩ h
    change (decide (b<0),a.toNat,b.natAbs,c.toNat)=(decide (y<0),x.toNat,y.natAbs,z.toNat) at h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨sg,ax,byz,cz⟩ := h
    change 0<a at ha
    change 0<x at hx
    change a≤c at hc
    change x≤z at hz
    have sign:b<0↔y<0:=by simpa using sg
    exact ⟨by omega,by omega,by omega⟩
  have h:=Set.ncard_le_ncard_of_injOn f (t:=↑((univ:Finset Bool) ×ˢ B)) sub inj
  simpa using h
def H1:Prop:=∃ c : ℝ,0<c∧∀ s : ℕ,0<s→ Squarefree s→ s%8=3 →
  ∃ L:ℝ,Tendsto (fun N:ℕ => ∑ n∈Icc 1 N,(jacobiSym n s:ℝ)/(n:ℝ)) atTop (𝓝 L) ∧
    c*(s:ℝ)^(-(1/8:ℝ))≤ L
def H2:Prop:=∀ s : ℕ,0<s→ Squarefree s→ s%8=3 →
  ∀ L:ℝ,Tendsto (fun N:ℕ => ∑ n∈Icc 1 N,(jacobiSym n s:ℝ)/(n:ℝ)) atTop (𝓝 L) →
  sqrt s*L ≤
    π*({v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1∧v.1≤v.2.2∧4*v.1*v.2.2=(s:ℤ)+v.2.1^2}.ncard:ℝ)
theorem main:H1→ H2→ OMA.q48.H1:=by
  rintro ⟨c,hc,hL⟩ hf
  refine ⟨c/(2*π),by positivity,?_⟩
  intro s hs hsq hm
  have p:0<(s:ℝ):=by exact_mod_cast hs
  obtain ⟨L,lim,lower⟩ := hL s hs hsq hm
  have b:=(mul_le_mul_of_nonneg_left lower (sqrt_nonneg _)).trans (hf s hs hsq hm L lim)
  have r:=(Nat.cast_le (α:=ℝ)).mpr (signs s hs)
  rw [Nat.cast_mul,Nat.cast_ofNat] at r
  have upper:=b.trans (mul_le_mul_of_nonneg_left r pi_pos.le)
  rw [sqrt_eq_rpow,show (s:ℝ)^(1/2:ℝ)*(c*(s:ℝ)^(-(1/8:ℝ)))=c*(s:ℝ)^(3/8:ℝ) by
    rw [mul_left_comm,←Real.rpow_add p]; norm_num] at upper
  apply (le_of_mul_le_mul_right _ (show (0:ℝ)<2*π by positivity))
  calc _ =c*(s:ℝ)^(3/8:ℝ):=by field_simp
       _ ≤ _ :=by linarith only [upper]
end OMA.q77
end
section
namespace OMA.q37
open Finset Polynomial NumberField NumberField.InfinitePlace NumberField.Units Real Filter
open scoped NumberField Topology
theorem quad_irred {s:ℕ} (hs:0<s):Irreducible (X^2+C (s:ℚ)):=by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_pow_add_C]; decide)
  intro x hx
  simp only [IsRoot.def,eval_add,eval_pow,eval_X,eval_C] at hx
  have:=Nat.cast_pos (α:=ℚ).mpr hs
  nlinarith [sq_nonneg x]
private theorem abs_det_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (M:Matrix ι ι ℝ) :
    |M.det|=1:=by rw [Matrix.det_isEmpty,abs_one]
private theorem factors (s:ℕ) (hs:0<s) [Fact (Irreducible (X^2+C (s:ℚ)))] :
    let K:=AdjoinRoot (X^2+C (s:ℚ))
    nrRealPlaces K=0∧nrComplexPlaces K=1∧regulator K=1∧2≤torsionOrder K:=by
  classical
  intro K
  let δ := AdjoinRoot.root (X^2+C (s:ℚ))
  have ds : δ^2=-(s:K):=by
    have h:=AdjoinRoot.eval₂_root (X^2+C (s:ℚ))
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [δ,map_natCast] using h
  have nr:nrRealPlaces K=0:=by
    apply nrRealPlaces_eq_zero_iff.mpr
    constructor
    intro v
    apply not_isReal_iff_isComplex.mp
    intro hv
    let e:=embedding_of_isReal hv
    have hh:(e δ)^2 = -(s:ℝ):=calc
      _ =e (δ^2):=(map_pow e δ 2).symm
      _ =e (-(s:K)):=congrArg e ds
      _ =_ :=by rw [map_neg,map_natCast]
    have:=(Nat.cast_pos (α:=ℝ)).mpr hs
    nlinarith [sq_nonneg (e δ)]
  have rank:Module.finrank ℚ K=2:=by
    let f : ℚ[X]:=X^2+C (s:ℚ)
    have nz:f≠0:=(quad_irred hs).ne_zero
    change Module.finrank ℚ (AdjoinRoot f)=2
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_add_C
  have card:=card_add_two_mul_card_eq_rank (K:=K)
  have nc:nrComplexPlaces K=1:=by omega
  have one:Units.rank K=0:=by
    rw [Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,nr,nc]
  haveI:IsEmpty (Fin (Units.rank K)):=by rw [one]; infer_instance
  letI:=(equivFinRank K).symm.isEmpty
  have reg:regulator K=1:=by rw [regulator_eq_det']; apply abs_det_empty
  have two:=torsionOrder_pos K
  obtain ⟨j,hj⟩ := even_torsionOrder K
  exact ⟨nr,nc,reg,by omega⟩
def H1:Prop:=∀ s : ℕ,∀ hs:0<s,Squarefree s→ s%8=3 →
  letI:Fact (Irreducible (X^2+C (s:ℚ))):=⟨quad_irred hs⟩
  let K:=AdjoinRoot (X^2+C (s:ℚ))
  ∀ n : ℕ,0<n→ (Nat.card {I:Ideal (𝓞 K) // Ideal.absNorm I=n}:ℤ) =
    ∑ a∈n.divisors,jacobiSym a s
def H2:Prop:=∀ s : ℕ,∀ hs:0<s,Squarefree s→ s%8=3 →
  letI:Fact (Irreducible (X^2+C (s:ℚ))):=⟨quad_irred hs⟩
  let K:=AdjoinRoot (X^2+C (s:ℚ))
  NumberField.discr K=-(s:ℤ)
def H3:Prop:=∀ s:ℕ,0<s→ s%8=3→ ∀ L:ℝ,
  Tendsto (fun n:ℕ => ∑ a∈Icc 1 n,(jacobiSym a s:ℝ)/(a:ℝ)) atTop (𝓝 L) →
  Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,∑ a∈k.divisors,(jacobiSym a s:ℝ))/(n:ℝ)) atTop (𝓝 L)
def H4:Prop:=∀ s : ℕ,∀ hs:0<s,Squarefree s→ s%8=3 →
  letI:Fact (Irreducible (X^2+C (s:ℚ))):=⟨quad_irred hs⟩
  let K:=AdjoinRoot (X^2+C (s:ℚ))
  classNumber K≤ {v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1∧v.1≤v.2.2∧4*v.1*v.2.2=(s:ℤ)+v.2.1^2}.ncard
theorem main:H1→ H2→ H3→ H4→ OMA.q77.H2:=by
  intro coefficients discriminant averages classes s hs hsq hm L hlim
  letI:Fact (Irreducible (X^2+C (s:ℚ))):=⟨quad_irred hs⟩
  let K:=AdjoinRoot (X^2+C (s:ℚ))
  let a (n:ℕ):=(Nat.card {I:Ideal (𝓞 K) // Ideal.absNorm I=n}:ℝ)
  have lim:Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,a k)/(n:ℝ)) atTop (𝓝 L):=by
    refine (averages s hs hm L hlim).congr (fun n => ?_)
    congr 1
    apply sum_congr rfl
    intro k hk
    have eq:=coefficients s hs hsq hm k (mem_Icc.mp hk).1
    dsimp only [a]
    exact_mod_cast eq.symm
  have hl:=LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg a lim
    (fun n=>Nat.cast_nonneg _)
  have hr:=tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hfun:(fun s:ℝ => (s-1)*LSeries (fun n=>(a n:ℂ)) s) =
      (fun s:ℝ => (s-1)*dedekindZeta K s):=by
    funext x
    simp only [dedekindZeta,a,Complex.ofReal_natCast]
  rw [hfun] at hl
  have eq:L=dedekindZeta_residue K:=Complex.ofReal_injective (tendsto_nhds_unique hl hr)
  obtain ⟨r,c,reg,u⟩ := factors s hs
  have disc:=discriminant s hs hsq hm
  have cl:=classes s hs hsq hm
  change NumberField.discr K=-(s:ℤ) at disc
  change classNumber K≤ {v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1∧v.1≤v.2.2∧4*v.1*v.2.2=(s:ℤ)+v.2.1^2}.ncard at cl
  rw [eq,dedekindZeta_residue_def,r,c,reg,disc]
  have pos:0< (s:ℝ):=by exact_mod_cast hs
  have un:(2:ℝ)≤torsionOrder K:=by exact_mod_cast u
  have sr:=sqrt_pos.mpr pos
  simp only [pow_zero,pow_one,one_mul,mul_one,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_pos pos]
  have sqp:=Real.sqrt_pos.mpr pos
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos (by positivity) sqp)]
  have v:((classNumber K):ℝ)≤ _ :=Nat.cast_le.mpr cl
  calc _ =(π*(classNumber K))*2*sqrt (s:ℝ):=by ring
       _ ≤ _ :=by rw [←mul_assoc]; gcongr
end OMA.q37
end
section
namespace ThreeSquares
theorem sq_mod_eight (x : ℤ):x^2%8=0∨x^2%8=1∨x^2%8=4:=by
  have h:x%8=0∨x%8=1∨x%8=2∨x%8=3∨x%8=4∨x%8=5 ∨
      x%8=6∨x%8=7:=by omega
  rcases h with h | h | h | h | h | h | h | h<;>simp [pow_two,Int.mul_emod,h]
theorem sq_mod_four (x : ℤ):(x%2=0∧x^2%4=0)∨(x%2=1∧x^2%4=1):=by
  have h:x%4=0∨x%4=1∨x%4=2∨x%4=3:=by omega
  rcases h with h | h | h | h
  · left; refine ⟨by omega,?_⟩; simp [pow_two,Int.mul_emod,h]
  · right; refine ⟨by omega,?_⟩; simp [pow_two,Int.mul_emod,h]
  · left; refine ⟨by omega,?_⟩; simp [pow_two,Int.mul_emod,h]
  · right; refine ⟨by omega,?_⟩; simp [pow_two,Int.mul_emod,h]
theorem q310 (x y z : ℤ) (h:(x^2+y^2+z^2)%4=0) :
    x%2=0∧y%2=0∧z%2=0:=by
  rcases sq_mod_four x with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;>
  rcases sq_mod_four y with ⟨hy,hy'⟩ | ⟨hy,hy'⟩ <;>
  rcases sq_mod_four z with ⟨hz,hz'⟩ | ⟨hz,hz'⟩ <;>
  omega
theorem not_sum_three_sq_of_form (a b : ℕ) (x y z : ℤ) :
    x^2+y^2+z^2≠((4^a*(8*b+7) : ℕ) : ℤ):=by
  induction a generalizing x y z with
  | zero =>
    intro h
    push_cast at h
    rcases sq_mod_eight x with hx | hx | hx <;>
    rcases sq_mod_eight y with hy | hy | hy <;>
    rcases sq_mod_eight z with hz | hz | hz <;>
    omega
  | succ a ih =>
    intro h
    have h4:(x^2+y^2+z^2)%4=0:=by
      rw [h]; push_cast
      have:(4 : ℤ)^(a+1)*(8*(b : ℤ)+7)=4*(4^a*(8*(b : ℤ)+7)):=by ring
      rw [this]; omega
    obtain ⟨hx,hy,hz⟩ := q310 x y z h4
    obtain ⟨x',rfl⟩ : ∃ x',x=2*x':=⟨x/2,by omega⟩
    obtain ⟨y',rfl⟩ : ∃ y',y=2*y':=⟨y/2,by omega⟩
    obtain ⟨z',rfl⟩ : ∃ z',z=2*z':=⟨z/2,by omega⟩
    apply ih x' y' z'
    push_cast at h ⊢
    have h':(4 : ℤ)^(a+1)*(8*(b : ℤ)+7)=4*(4^a*(8*(b : ℤ)+7)):=by ring
    rw [h'] at h
    linarith
theorem sum_three_sq_four_mul (n : ℤ) :
    (∃ x y z : ℤ,x^2+y^2+z^2=n)→ ∃ x y z : ℤ,x^2+y^2+z^2=4*n:=by
  rintro ⟨x,y,z,rfl⟩
  exact ⟨2*x,2*y,2*z,by ring⟩
theorem exists_form_decomp (n : ℕ) (hn:0< n):∃ a m : ℕ,n=4^a*m∧m%4≠0:=by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h:n%4=0
    · obtain ⟨a,m,hk,hm⟩ := ih (n/4) (by omega) (by omega)
      refine ⟨a+1,m,?_,hm⟩
      rw [pow_succ,mul_assoc,mul_comm 4 m,← mul_assoc,← hk]
      omega
    · exact ⟨0,n,by simp,h⟩
end ThreeSquares
namespace ThreeSquares
def bA (A B C p r : ℤ) : ℤ := A*p^2+2*B*p*r+C*r^2
def bB (A B C p q r s : ℤ) : ℤ := A*p*q+B*(p*s+q*r)+C*r*s
def q62 (A B C : ℤ):Prop :=
  ∃ p q r s : ℤ,p*s-q*r=1∧0< bA A B C p r ∧
    -bA A B C p r≤ 2*bB A B C p q r s ∧
    2*bB A B C p q r s≤ bA A B C p r∧bA A B C p r≤ bA A B C q s
theorem q62.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd:p*s-q*r=1)
    (hA:A1=bA A B C p r) (hB:B1=bB A B C p q r s) (hC:C1=bA A B C q s)
    (h:q62 A1 B1 C1):q62 A B C:=by
  obtain ⟨p',q',r',s',hd',h1,h2,h3,h4⟩ := h
  have eA:bA A1 B1 C1 p' r'=bA A B C (p*p'+q*r') (r*p'+s*r'):=by
    subst hA hB hC; simp only [bA,bB]; ring
  have eB:bB A1 B1 C1 p' q' r' s' =
      bB A B C (p*p'+q*r') (p*q'+q*s') (r*p'+s*r') (r*q'+s*s'):=by
    subst hA hB hC; simp only [bA,bB]; ring
  have eC:bA A1 B1 C1 q' s'=bA A B C (p*q'+q*s') (r*q'+s*s'):=by
    subst hA hB hC; simp only [bA,bB]; ring
  rw [eA] at h1 h2 h3 h4
  rw [eB] at h2 h3
  rw [eC] at h4
  refine ⟨_,_,_,_,?_,h1,h2,h3,h4⟩
  have e:(p*p'+q*r')*(r*q'+s*s')-(p*q'+q*s')*(r*p'+s*r') =
      (p*s-q*r)*(p'*s'-q'*r'):=by ring
  rw [e,hd,hd']; norm_num
theorem q225 (a b : ℤ) (ha:0< a) :
    ∃ k : ℤ,-a≤ 2*(b-k*a)∧2*(b-k*a)≤ a:=by
  have h1:=Int.emod_nonneg (2*b+a) (show 2*a≠0 by omega)
  have h2:=Int.emod_lt_of_pos (2*b+a) (show 0< 2*a by omega)
  have h3:=Int.emod_add_mul_ediv (2*b+a) (2*a)
  refine ⟨(2*b+a)/(2*a),?_,?_⟩ <;> nlinarith
theorem q468:∀ n : ℕ,∀ A B C : ℤ,A≤ n→ 0< A→ 0< A*C-B^2→ q62 A B C:=by
  intro n
  induction n with
  | zero =>
    intro A B C h1 h2 _
    exfalso
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k,hk1,hk2⟩ := q225 A B hA
    obtain ⟨B1,hB1⟩ : ∃ B1,B1=B-k*A:=⟨_,rfl⟩
    obtain ⟨C1,hC1⟩ : ∃ C1,C1=A*k^2-2*B*k+C:=⟨_,rfl⟩
    rw [← hB1] at hk1 hk2
    have hD1:A*C1-B1^2=A*C-B^2:=by subst hB1 hC1; ring
    have key:q62 A B1 C1:=by
      by_cases hc:A≤ C1
      · have e1:bA A B1 C1 1 0=A:=by simp only [bA]; ring
        have e2:bB A B1 C1 1 0 0 1=B1:=by simp only [bB]; ring
        have e3:bA A B1 C1 0 1=C1:=by simp only [bA]; ring
        refine ⟨1,0,0,1,by ring,?_,?_,?_,?_⟩
        · rw [e1]; exact hA
        · rw [e1,e2]; exact hk1
        · rw [e1,e2]; exact hk2
        · rw [e1,e3]; exact hc
      · have hC1pos:0< C1:=by
          by_contra h
          rw [not_lt] at h
          nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h),sq_nonneg B1]
        have hD2:0< C1*A-(-B1)^2:=by
          have:C1*A-(-B1)^2=A*C1-B1^2:=by ring
          linarith
        have h:=ih C1 (-B1) A (by omega) hC1pos hD2
        refine q62.comp 0 (-1) 1 0 (by ring) ?_ ?_ ?_ h<;>simp only [bA,bB]<;>ring
    refine q62.comp 1 (-k) 0 1 (by ring) ?_ ?_ ?_ key
    · simp only [bA]; ring
    · simp only [bB]; rw [hB1]; ring
    · simp only [bA]; rw [hC1]; ring
theorem q235 (A B C : ℤ) (hA:0< A) (hD:0< A*C-B^2) :
    ∃ p q r s : ℤ,p*s-q*r=1∧0< bA A B C p r ∧
      -bA A B C p r≤ 2*bB A B C p q r s ∧
      2*bB A B C p q r s≤ bA A B C p r∧bA A B C p r≤ bA A B C q s ∧
      bA A B C p r*bA A B C q s-bB A B C p q r s^2=A*C-B^2:=by
  obtain ⟨p,q,r,s,hd,h⟩ := q468 A.toNat A B C (Int.self_le_toNat A) hA hD
  refine ⟨p,q,r,s,hd,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  have e:bA A B C p r*bA A B C q s-bB A B C p q r s^2 =
      (A*C-B^2)*(p*s-q*r)^2:=by simp only [bA,bB]; ring
  rw [e,hd]; ring
theorem q433 (A B C D : ℤ) (hpos:0< A) (hl : -A≤ 2*B) (hu:2*B≤ A)
    (hle:A≤ C) (hdet:A*C-B^2=D):3*A^2≤ 4*D:=by
  have e1:0≤ (A-2*B)*(A+2*B):=mul_nonneg (by linarith) (by linarith)
  have e2:A*A≤ A*C:=mul_le_mul_of_nonneg_left hle hpos.le
  nlinarith
theorem q464 (a c22 c12 A : ℤ) (hge:2≤ a) (hminor:c22*a-c12^2=A)
    (hpos:0< A) (hbound:3*A^2≤ 4*a) (hk1 : -a≤ 2*c12) (hk2:2*c12≤ a) :
    c22< a:=by
  by_contra h
  rw [not_lt] at h
  have e0:0≤ (a-2*c12)*(a+2*c12):=mul_nonneg (by linarith) (by linarith)
  have e2:a*a≤ c22*a:=mul_le_mul_of_nonneg_right h (by linarith)
  have e3:3*a^2≤ 4*A:=by nlinarith
  have e3':2*a≤ a*a:=mul_le_mul_of_nonneg_right hge (by linarith)
  have e4:3*a≤ 2*A:=by nlinarith
  have e5:9*A^2≤ 8*A:=by linarith
  have e6:0≤ A*(A-1):=mul_nonneg hpos.le (by linarith)
  nlinarith
def q116 (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  a11*x^2+a22*y^2+a33*z^2+2*a12*x*y+2*a13*x*z+2*a23*y*z
def IsSum3 (f : ℤ → ℤ → ℤ → ℤ):Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ,∀ x y z : ℤ,
    f x y z=(u11*x+u12*y+u13*z)^2+(u21*x+u22*y+u23*z)^2 +
      (u31*x+u32*y+u33*z)^2
theorem IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg:∀ x y z : ℤ,f x y z=g (m11*x+m12*y+m13*z)
      (m21*x+m22*y+m23*z) (m31*x+m32*y+m33*z))
    (h:IsSum3 g):IsSum3 f:=by
  obtain ⟨u11,u12,u13,u21,u22,u23,u31,u32,u33,hu⟩ := h
  refine ⟨u11*m11+u12*m21+u13*m31,u11*m12+u12*m22+u13*m32,
    u11*m13+u12*m23+u13*m33,u21*m11+u22*m21+u23*m31,
    u21*m12+u22*m22+u23*m32,u21*m13+u22*m23+u23*m33,
    u31*m11+u32*m21+u33*m31,u31*m12+u32*m22+u33*m32,
    u31*m13+u32*m23+u33*m33,?_⟩
  intro x y z
  rw [hfg,hu]
  ring
theorem q450 (a12 a13 a22 a23 a33 : ℤ) (h2:0< a22-a12^2)
    (h3:a22*a33+2*a12*a13*a23-a23^2-a22*a13^2-a33*a12^2=1) :
    IsSum3 (q116 1 a12 a13 a22 a23 a33):=by
  have hD:(a22-a12^2)*(a33-a13^2)-(a23-a12*a13)^2=1:=by
    linear_combination h3
  obtain ⟨p,q,r,s,hd,hpos,hl,hu,hle,hdet⟩ :=
    q235 (a22-a12^2) (a23-a12*a13) (a33-a13^2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  obtain ⟨A',hA'⟩ : ∃ A',A'=bA (a22-a12^2) (a23-a12*a13) (a33-a13^2) p r :=
    ⟨_,rfl⟩
  obtain ⟨B',hB'⟩ :
      ∃ B',B'=bB (a22-a12^2) (a23-a12*a13) (a33-a13^2) p q r s:=⟨_,rfl⟩
  obtain ⟨C',hC'⟩ : ∃ C',C'=bA (a22-a12^2) (a23-a12*a13) (a33-a13^2) q s :=
    ⟨_,rfl⟩
  rw [← hA'] at hpos hl hu hdet hle
  rw [← hB'] at hl hu hdet
  rw [← hC'] at hle hdet
  have hA1:A'=1:=by nlinarith
  subst hA1
  have hB0:B'=0:=by omega
  subst hB0
  have hC1:C'=1:=by linarith
  subst hC1
  simp only [bA,bB] at hA' hB' hC'
  refine ⟨1,a12,a13,0,s,-q,0,-r,p,?_⟩
  intro x y z
  simp only [q116]
  linear_combination
    (-((a22-a12^2)*y^2+2*(a23-a12*a13)*y*z+(a33-a13^2)*z^2) *
      (p*s-q*r+1))*hd-(s*y-q*z)^2*hA' -
      2*(s*y-q*z)*(-r*y+p*z)*hB'-(-r*y+p*z)^2*hC'
theorem q469:∀ n : ℕ,∀ a11 a12 a13 a22 a23 a33 : ℤ,a11≤ n→ 0< a11 →
    0< a11*a22-a12^2 →
    a11*a22*a33+2*a12*a13*a23-a11*a23^2-a22*a13^2-a33*a12^2=1 →
    IsSum3 (q116 a11 a12 a13 a22 a23 a33):=by
  intro n
  induction n with
  | zero =>
    intro a11 a12 a13 a22 a23 a33 h0 h1 _ _
    exfalso
    omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3
    by_cases hone:a11=1
    · subst hone
      exact q450 a12 a13 a22 a23 a33 (by linarith) (by linarith)
    have hge:2≤ a11:=by omega
    have hD:(a11*a22-a12^2)*(a11*a33-a13^2)-(a11*a23-a12*a13)^2 =
        a11:=by linear_combination a11*h3
    obtain ⟨p,q,r,s,hd,hpos,hl,hu,hle,hdet⟩ :=
      q235 (a11*a22-a12^2) (a11*a23-a12*a13) (a11*a33-a13^2) h2
        (by rw [hD]; exact h1)
    rw [hD] at hdet
    obtain ⟨b12,hb12⟩ : ∃ b12,b12=a12*p+a13*r:=⟨_,rfl⟩
    obtain ⟨b13,hb13⟩ : ∃ b13,b13=a12*q+a13*s:=⟨_,rfl⟩
    obtain ⟨b22,hb22⟩ : ∃ b22,b22=a22*p^2+2*a23*p*r+a33*r^2:=⟨_,rfl⟩
    obtain ⟨b23,hb23⟩ : ∃ b23,b23=a22*p*q+a23*(p*s+q*r)+a33*r*s :=
      ⟨_,rfl⟩
    obtain ⟨b33,hb33⟩ : ∃ b33,b33=a22*q^2+2*a23*q*s+a33*s^2:=⟨_,rfl⟩
    obtain ⟨k,hk1,hk2⟩ := q225 a11 b12 h1
    obtain ⟨c12,hc12⟩ : ∃ c12,c12=b12-k*a11:=⟨_,rfl⟩
    obtain ⟨c22,hc22⟩ : ∃ c22,c22=b22-2*k*b12+k^2*a11:=⟨_,rfl⟩
    obtain ⟨c23,hc23⟩ : ∃ c23,c23=b23-k*b13:=⟨_,rfl⟩
    rw [← hc12] at hk1 hk2
    obtain ⟨A',hA'⟩ :
        ∃ A',A'=bA (a11*a22-a12^2) (a11*a23-a12*a13) (a11*a33-a13^2) p r :=
      ⟨_,rfl⟩
    obtain ⟨B',hB'⟩ : ∃ B',B' =
        bB (a11*a22-a12^2) (a11*a23-a12*a13) (a11*a33-a13^2) p q r s :=
      ⟨_,rfl⟩
    obtain ⟨C',hC'⟩ :
        ∃ C',C'=bA (a11*a22-a12^2) (a11*a23-a12*a13) (a11*a33-a13^2) q s :=
      ⟨_,rfl⟩
    rw [← hA'] at hpos hl hu hdet hle
    rw [← hB'] at hl hu hdet
    rw [← hC'] at hle hdet
    have hbound:3*A'^2≤ 4*a11:=q433 A' B' C' a11 hpos hl hu hle hdet
    have hminor:c22*a11-c12^2=A':=by
      rw [hA']; subst hc12 hc22 hb12 hb22; simp only [bA]; ring
    have hc22pos:0< c22:=by
      by_contra h
      rw [not_lt] at h
      have e1:=mul_nonneg h1.le (neg_nonneg.mpr h)
      have e2:=sq_nonneg c12
      clear ih hdet hD hb12 hb13 hb22 hb23 hb33 hc12 hc22 hc23 hA' hB' hC'
      nlinarith
    have hlt:c22< a11:=q464 a11 c22 c12 A' hge hminor hpos hbound hk1 hk2
    have hdet3:c22*a11*b33+2*c12*c23*b13-c22*b13^2-a11*c23^2 -
        b33*c12^2=1:=by
      have e:c22*a11*b33+2*c12*c23*b13-c22*b13^2-a11*c23^2 -
          b33*c12^2 =
          (a11*a22*a33+2*a12*a13*a23-a11*a23^2-a22*a13^2 -
            a33*a12^2)*(p*s-q*r)^2:=by
        subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33; ring
      rw [e,h3,hd]; norm_num
    have hIH:=ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3
    refine IsSum3.of_subst 0 s (-q) 1 (k*s) (-(k*q)) 0 (-r) p ?_ hIH
    intro x y z
    subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33
    simp only [q116]
    linear_combination
      (-(a22*y^2+a33*z^2+2*a23*y*z)*(p*s-q*r+1) -
        2*a12*x*y-2*a13*x*z)*hd
theorem q422 (a11 a12 a13 a22 a23 a33 : ℤ) (h1:0< a11) (h2:0< a11*a22-a12^2)
    (h3:a11*a22*a33+2*a12*a13*a23-a11*a23^2-a22*a13^2-a33*a12^2=1) :
    ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ,∀ x y z : ℤ,
      a11*x^2+a22*y^2+a33*z^2+2*a12*x*y+2*a13*x*z+2*a23*y*z =
        (u11*x+u12*y+u13*z)^2+(u21*x+u22*y+u23*z)^2+(u31*x+u32*y+u33*z)^2 :=
  q469 a11.toNat a11 a12 a13 a22 a23 a33 (Int.self_le_toNat a11) h1 h2 h3
end ThreeSquares
namespace ThreeSquares
open scoped NumberTheorySymbols
lemma q199 (p d : ℕ) (hp:p.Prime) (h:J(-(d : ℤ) | p)=1) :
    ∃ b : ℤ,(p : ℤ)∣b^2+d:=by
  have:Fact p.Prime:=⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0:((-(d : ℤ) : ℤ):ZMod p)≠0:=by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x,hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ),?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx
lemma q236 (p d : ℕ):J(-(d : ℤ) | p)=J(-1 | p)*J((d : ℤ) | p):=by
  rw [← jacobiSym.mul_left,neg_one_mul]
lemma q385 (p d : ℕ) (hp4:p%4=1) (hd4:d%4=1) (hdvd:d∣p+1) :
    J(-(d : ℤ) | p)=1:=by
  have hpodd:Odd p:=Nat.odd_iff.mpr (by omega)
  have hdodd:Odd d:=Nat.odd_iff.mpr (by omega)
  have h1:J(-1 | p)=1:=by
    rw [jacobiSym.at_neg_one hpodd,ZMod.χ₄_nat_one_mod_four hp4]
  have h2:J((d : ℤ) | p)=J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd
  have h3:J((p : ℤ) | d)=J(-1 | d):=by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e:(p : ℤ) - -1=((p+1 : ℕ) : ℤ):=by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have h4:J(-1 | d)=1:=by
    rw [jacobiSym.at_neg_one hdodd,ZMod.χ₄_nat_one_mod_four hd4]
  rw [q236,h1,h2,h3,h4]; rfl
lemma q423 (p d : ℕ) (hd8:d%8=1∨d%8=3) (hdvd:d∣2*p+1) :
    J((p : ℤ) | d)=1:=by
  have hdodd:Odd d:=Nat.odd_iff.mpr (by omega)
  have h3:J(2*(p : ℤ) | d)=J(-1 | d):=by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e:2*(p : ℤ) - -1=((2*p+1 : ℕ) : ℤ):=by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rw [jacobiSym.mul_left,jacobiSym.at_two hdodd,jacobiSym.at_neg_one hdodd,
    ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at h3
  rcases hd8 with h | h
  · have h2:d%2=1:=by omega
    have h4:d%4=1:=by omega
    simpa [h,h2,h4] using h3
  · have h2:d%2=1:=by omega
    have h4:d%4=3:=by omega
    simpa [h,h2,h4] using h3
lemma q386 (p d : ℕ)
    (hres:(p%4=1∧(d%8=1∨d%8=3))∨(p%4=3∧d%8=3))
    (hdvd:d∣2*p+1):J(-(d : ℤ) | p)=1:=by
  have hpodd:Odd p:=Nat.odd_iff.mpr (by omega)
  have hdodd:Odd d:=Nat.odd_iff.mpr (by omega)
  have hpd:J((p : ℤ) | d)=1:=q423 p d (by omega) hdvd
  rw [q236,jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4,-⟩ | ⟨hp4,hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd,hpd]; rfl
  · have hd4:d%4=3:=by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4,hpd]; rfl
lemma q180 (N r : ℕ) (hN:0< N) (hr:r.Coprime (4*N))
    (hlt:r< 4*N):∃ p j : ℕ,p.Prime∧p=4*N*j+r:=by
  obtain ⟨p,-,hp,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q:=4*N) (a:=r) (by omega) hr
  refine ⟨p,p/(4*N),hp,?_⟩
  have h1:=Nat.div_add_mod p (4*N)
  have h2:p%(4*N)=r:=by
    have:p%(4*N)=r%(4*N):=hmod
    rw [this,Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm
lemma q209 (N r a b : ℕ) (hodd:r%2=1) (h:a*r+1=b*N) :
    r.Coprime (4*N):=by
  apply Nat.Coprime.mul_right
  · have:Nat.Coprime r (2^2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1:Nat.gcd r N∣a*r:=Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2:Nat.gcd r N∣a*r+1:=by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)
lemma lift_two (p d : ℕ) (hp2:p%2=1) (hd:d%2=1) (b0 : ℤ)
    (h:(p : ℤ)∣b0^2+d):∃ b : ℤ,(2*p : ℤ)∣b^2+d:=by
  obtain ⟨b,hb2,hb⟩ : ∃ b : ℤ,b%2=1∧(p : ℤ)∣b^2+d:=by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · refine ⟨b0+p,by omega,?_⟩
      have:(b0+p)^2+(d : ℤ)=(b0^2+d)+p*(2*b0+p):=by ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0,h1,h⟩
  refine ⟨b,?_⟩
  have hcop:IsCoprime (2 : ℤ) (p : ℤ):=by
    have:Nat.Coprime 2 p:=Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k,hk⟩ : ∃ k : ℤ,b=2*k+1:=⟨b/2,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m : ℤ,(d : ℤ)=2*m+1:=⟨(d : ℤ)/2,by omega⟩
  exact ⟨2*k^2+2*k+m+1,by rw [hk,hm]; ring⟩
lemma q152 (N r c : ℕ) (hN:2≤ N) (hrel:2*r+1=c*N) (hc:c%2=1)
    (hres:(r%4=1∧(c%8=1∨c%8=3))∨(r%4=3∧c%8=3))
    (hlt:r< 4*N) :
    ∃ d b : ℤ,0< d∧0< d*N-1∧(d*N-1)∣b^2+d:=by
  have hcop:r.Coprime (4*N):=q209 N r 2 c (by omega) hrel
  obtain ⟨p,j,hp,hpeq⟩ := q180 N r (by omega) hcop hlt
  have hp4:p%4=r%4:=by
    rw [hpeq,mul_assoc,Nat.mul_add_mod]
  have hdN:(8*j+c)*N=2*p+1:=by
    rw [hpeq]; linear_combination -hrel
  have hd8:(8*j+c)%8=c%8:=by rw [Nat.mul_add_mod]
  have hjac:J(-((8*j+c : ℕ) : ℤ) | p)=1 :=
    q386 p (8*j+c) (by omega) ⟨N,hdN.symm⟩
  obtain ⟨b0,hb0⟩ := q199 p (8*j+c) hp hjac
  obtain ⟨b,hb⟩ := lift_two p (8*j+c) (by omega) (by omega) b0 hb0
  have hdN':(((8*j+c : ℕ) : ℤ))*N-1=2*p:=by
    have:(((8*j+c)*N : ℕ) : ℤ)=((2*p+1 : ℕ) : ℤ):=by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((8*j+c : ℕ) : ℤ),b,?_,?_,?_⟩
  · have:0< 8*j+c:=by omega
    exact_mod_cast this
  · rw [hdN']
    have:=hp.pos
    positivity
  · rw [hdN']; exact hb
lemma q424 (N : ℕ) (hN:N%4=2) :
    ∃ d b : ℤ,0< d∧0< d*N-1∧(d*N-1)∣b^2+d:=by
  obtain ⟨r,rfl⟩ : ∃ r,N=r+1:=⟨N-1,by omega⟩
  have hcop:r.Coprime (4*(r+1)):=q209 (r+1) r 1 1 (by omega) (by ring)
  obtain ⟨p,j,hp,hpeq⟩ := q180 (r+1) r (by omega) hcop (by omega)
  have hp4:p%4=1:=by
    rw [hpeq,mul_assoc,Nat.mul_add_mod]; omega
  have hdN:(4*j+1)*(r+1)=p+1:=by
    rw [hpeq]; ring
  have hjac:J(-((4*j+1 : ℕ) : ℤ) | p)=1 :=
    q385 p (4*j+1) hp4 (by omega) ⟨r+1,hdN.symm⟩
  obtain ⟨b,hb⟩ := q199 p (4*j+1) hp hjac
  have hdN':(((4*j+1 : ℕ) : ℤ))*((r+1 : ℕ) : ℤ)-1=p:=by
    have:(((4*j+1)*(r+1) : ℕ) : ℤ)=((p+1 : ℕ) : ℤ):=by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((4*j+1 : ℕ) : ℤ),b,?_,?_,?_⟩
  · have:0< 4*j+1:=by omega
    exact_mod_cast this
  · rw [hdN']
    exact_mod_cast hp.pos
  · rw [hdN']; exact hb
theorem q425 (n : ℤ) (hn:2≤ n) (h4:n%4≠0) (h8:n%8≠7) :
    ∃ d b : ℤ,0< d∧0< d*n-1∧(d*n-1)∣b^2+d:=by
  lift n to ℕ using by omega
  have hN:2≤ n:=by exact_mod_cast hn
  have hcases:n%4=2∨n%8=1∨n%8=3∨n%8=5:=by omega
  rcases hcases with h | h | h | h
  · exact q424 n h
  · exact q152 n ((3*n-1)/2) 3 hN (by omega) (by omega) (by omega) (by omega)
  · exact q152 n ((n-1)/2) 1 hN (by omega) (by omega) (by omega) (by omega)
  · exact q152 n ((3*n-1)/2) 3 hN (by omega) (by omega) (by omega) (by omega)
end ThreeSquares
namespace ThreeSquares
theorem q358 (n : ℤ) (hn:0≤ n) (h4:n%4≠0) (h8:n%8≠7) :
    ∃ x y z : ℤ,x^2+y^2+z^2=n:=by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1:n=1:=by omega
    exact ⟨1,0,0,by rw [h1]; norm_num⟩
  · obtain ⟨d,b,hd,hdn,a11,ha11⟩ := q425 n hge h4 h8
    have hpos:0< a11:=by
      have hb:0< b^2+d:=by positivity
      rw [ha11] at hb
      by_contra hneg
      have:(d*n-1)*a11≤ 0:=mul_nonpos_of_nonneg_of_nonpos hdn.le (not_lt.mp hneg)
      linarith
    obtain ⟨u11,u12,u13,u21,u22,u23,u31,u32,u33,hU⟩ :=
      q422 a11 b 1 (d*n-1) 0 n hpos
        (by
          have e:a11*(d*n-1)-b^2=d:=by linear_combination (-1 : ℤ)*ha11
          rw [e]; exact hd) (by linear_combination (-n)*ha11)
    refine ⟨u13,u23,u33,?_⟩
    have:=hU 0 0 1
    linear_combination -this
end ThreeSquares
end
section
section
namespace q26
open Finset Quaternion
abbrev q24:=Quaternion ℤ
lemma normSq_mk (a b c d : ℤ):Quaternion.normSq (⟨a,b,c,d⟩:q24)=a^2+b^2+c^2+d^2:=Quaternion.normSq_def' _
lemma neg_mk (a b c d : ℤ) : -(⟨a,b,c,d⟩:q24)=⟨-a,-b,-c,-d⟩ := rfl
abbrev q411:=Quaternion.equivProd ℤ
noncomputable def q53 (N : ℕ):Finset q24 :=
  let I:=Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map q411.symm.toEmbedding).filter (fun q=>Quaternion.normSq q=N)
@[simp] lemma mem_quatShell {q:q24} {N : ℕ}:q∈q53 N↔Quaternion.normSq q=N:=by
  simp only [q53,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn=>⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2=(N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ)≤ a∧a≤ N)∧(- (N:ℤ)≤ b∧b≤ N) ∧
    (- (N:ℤ)≤ c∧c≤ N) ∧ - (N:ℤ)≤ d∧d≤ N
  have hb (x : ℤ) (h:x^2≤ N) : -(N:ℤ)≤ x∧x≤ N:=by
    constructor<;>by_contra! he
    · have:=mul_nonneg_of_nonpos_of_nonpos (by omega:x≤ 0) (by omega:x+1≤ 0)
      nlinarith
    · have:=mul_nonneg (by omega:0≤ x) (by omega:0≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩
end q26
end
section
namespace q26
open Matrix Quaternion
variable {K:Type*} [Field K]
def matrixOf (a b:K) (x:Quaternion K):Matrix (Fin 2) (Fin 2) K :=
  !![x.re+a*x.imJ+b*x.imK,x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK,x.re-a*x.imJ-b*x.imK]
def q54 (a b:K) (hab:a^2+b^2 = -1):Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun:=matrixOf a b
  map_zero':=by ext i j; fin_cases i<;>fin_cases j<;>simp [matrixOf]
  map_one':=by ext i j; fin_cases i<;>fin_cases j<;>simp [matrixOf]
  map_add' x y:=by ext i j; fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring
  map_mul' x y:=by
    have hb:b^2= -1-a^2:=by linear_combination hab
    ext i j
    fin_cases i<;>fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two]<;>ring_nf<;>rw [hb]<;>ring
lemma q434 (a b:K) (hab:a^2+b^2 = -1) (x:Quaternion K) :
    (q54 a b hab x).det=normSq x:=by
  change (matrixOf a b x).det=_
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab
lemma q412 (a b:K) (hab:a^2+b^2 = -1) (x:Quaternion K) :
    (q54 a b hab x).trace=2*x.re:=by
  change (matrixOf a b x).trace=_
  simp [Matrix.trace_fin_two,matrixOf]
  ring
lemma q426 (a b:K) (hab:a^2+b^2 = -1) (x:Quaternion K) :
    q54 a b hab (star x)=(q54 a b hab x).adjugate:=by
  change matrixOf a b (star x)=(matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring
def q71 (a b:K) (m:Matrix (Fin 2) (Fin 2) K):Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1)+b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1)-a*(m 0 1+m 1 0))/2⟩
lemma q435 (a b:K) (hab:a^2+b^2 = -1) (htwo:(2:K)≠0) :
    Function.Bijective (q54 a b hab):=by
  have hb:b^2 = -1-a^2:=by linear_combination hab
  have left:Function.LeftInverse (q71 a b) (q54 a b hab):=by
    intro x
    change q71 a b (matrixOf a b x)=x
    ext<;>dsimp [matrixOf,q71]<;>field_simp<;>ring_nf<;>rw [hb]<;>ring
  have right:Function.RightInverse (q71 a b) (q54 a b hab):=by
    intro M
    change matrixOf a b (q71 a b M)=M
    ext i j
    fin_cases i<;>fin_cases j<;>dsimp [matrixOf,q71]<;>field_simp<;>ring_nf<;>rw [hb]<;>ring
  exact ⟨left.injective,right.surjective⟩
lemma q380 (p : ℕ) [Fact p.Prime] (hp:p≠2) :
    ∃ a b:ZMod p,a^2+b^2 = -1∧(2:ZMod p)≠0:=by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have:=(Nat.dvd_prime Nat.prime_two).mp hh
    have:=(Fact.out:p.Prime).ne_one
    tauto
end q26
end
section
namespace q26
open Matrix
variable {K:Type*} [Field K]
abbrev M2 (K:Type*):=Matrix (Fin 2) (Fin 2) K
abbrev V2 (K:Type*):=Fin 2→ K
def q22 (l:Option K) (M:M2 K):Prop :=
  match l with
  | none=>∀ j,M 0 j=0
  | some r=>∀ j,M 1 j=r*M 0 j
def direction (l:Option K):V2 K:=match l with
  | none => ![0,1]
  | some r => ![1,r]
def rowOf (l:Option K) (M:M2 K):V2 K:=match l with
  | none=>M 1
  | some _ =>M 0
lemma q107 {l:Option K} {M:M2 K} (h:q22 l M) :
    vecMulVec (direction l) (rowOf l M)=M:=by
  ext i j
  cases l<;>fin_cases i<;>fin_cases j<;>simp_all [q22,rowOf,direction,vecMulVec]
lemma q90 {l:Option K} {M:M2 K} (h:q22 l M) (B:M2 K) :
    q22 l (M*B):=by
  cases l with
  | none=>change ∀ j,M 0 j=0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j,M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]
lemma q436 {l:Option K} {M:M2 K} (h:q22 l M) (t:K) :
    q22 l (t • M):=by
  cases l with
  | none=>change ∀ j,M 0 j=0 at h; intro j; simp [h]
  | some r=>intro j; change ∀ j,M 1 j=r*M 0 j at h; simp [h,mul_left_comm]
lemma q451 {l:Option K} {M:M2 K} (h:q22 l M):M.det=0:=by
  cases l<;>simp_all [q22,Matrix.det_fin_two]<;>ring
lemma line_unique (M:M2 K) (h:M≠0) (hd:M.det=0):∃! l,q22 l M:=by
  by_cases h0:∀ j,M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j,M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i<;>simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j<;>fin_cases k
      · rfl
      · change M 1 1*M 0 0=M 1 0*M 0 1; linear_combination hd
      · change M 1 0*M 0 1=M 1 1*M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm
lemma q210 {l:Option K} {A:M2 K} (hA:A≠0)
    (hdl:q22 l A) (B:M2 K):A.adjugate*B=0↔q22 l B:=by
  by_cases hr:rowOf l A=0
  · have:=q107 hdl
    rw [hr,Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j,A 0 j=0 at hdl
    change A 1 i≠0 at hi
    constructor
    · intro h j
      have h₀:=congrArg (fun M:M2 K=>M 0 j) h
      have h₁:=congrArg (fun M:M2 K=>M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i<;>grind
    · intro h; change ∀ j,B 0 j=0 at h; ext i j; fin_cases i<;>simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j,A 1 j=r*A 0 j at hdl
    change A 0 i≠0 at hi
    constructor
    · intro h j
      have h₀:=congrArg (fun M:M2 K=>M 0 j) h
      have h₁:=congrArg (fun M:M2 K=>M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0*B 1 j=A 0 0*(r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1*B 1 j=A 0 1*(r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j,B 1 j=r*B 0 j at h
      ext i j; fin_cases i<;>simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]<;>ring
lemma reversed_product_zero {A B:M2 K} (ha:A.det=0) (hb:B.det=0)
    (hab:A*B≠0) (htr:(A*B).trace=0):B*A=0:=by
  obtain ⟨l,hl,_⟩ := line_unique A (by rintro rfl; simp at hab) ha
  obtain ⟨m,hm,_⟩ := line_unique B (by rintro rfl; simp at hab) hb
  rw [←q107 hl,←q107 hm] at hab htr ⊢
  let u:=direction l
  let v:=rowOf l A
  let x:=direction m
  let y:=rowOf m B
  have mul (a b c d:V2 K):vecMulVec a b*vecMulVec c d=(b ⬝ᵥ c) • vecMulVec a d:=by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [mul_left_comm]
  rw [mul] at hab htr ⊢
  have hd:(v ⬝ᵥ x)≠0:=by intro h; exact hab (by rw [show rowOf l A ⬝ᵥ direction m=0 from h,zero_smul])
  rw [Matrix.trace_smul,Matrix.trace_vecMulVec] at htr
  have e:=(mul_eq_zero.mp htr).resolve_left hd
  rw [dotProduct_comm,e,zero_smul]
end q26
end
section
namespace q26
open Quaternion
def q33 (p : ℕ) (q:Quaternion ℤ):Quaternion (ZMod p):=⟨q.re,q.imI,q.imJ,q.imK⟩
def red (p : ℕ):Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun:=q33 p
  map_add' x y:=by apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]<;>simp [q33]
  map_mul' x y:=by
    apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]<;>simp [q33]
  map_zero':=by ext<;>simp [q33]
  map_one':=by ext<;>simp [q33]
lemma q437 (p : ℕ) (x:Quaternion ℤ):red p x=q33 p x:=rfl
lemma q253 (p : ℕ) (x:Quaternion ℤ):red p (star x)=star (red p x):=by
  change q33 p (star x)=star (q33 p x)
  apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]<;>simp [q33]
lemma q75 (p : ℕ) (x:Quaternion ℤ):((normSq x:ℤ):ZMod p)=normSq (red p x):=by
  rw [normSq_def',normSq_def']
  simp [q437,q33]
lemma q254 (p : ℕ) (t : ℤ) (x:Quaternion ℤ) :
    red p (t • x)=(t:ZMod p) • red p x:=by
  change q33 p (t • x)=(t:ZMod p) • q33 p x
  apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul]<;>simp [q33,smul_eq_mul]
lemma norm_smul (t : ℤ) (x:Quaternion ℤ):normSq (t • x)=t^2*normSq x:=by
  rw [← coe_mul_eq_smul,map_mul,normSq_coe]
lemma q56 (m : ℕ) (q:Quaternion ℤ):red m q=0↔∃ v:Quaternion ℤ,q=(m:ℤ) • v:=by
  constructor
  · intro h
    have hd (a : ℤ) (ha:(a:ZMod m)=0):a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q:Quaternion (ZMod m)=>q.re) h)) (hd b (congrArg (fun q:Quaternion (ZMod m)=>q.imI) h))
        (hd c (congrArg (fun q:Quaternion (ZMod m)=>q.imJ) h)) (hd d (congrArg (fun q:Quaternion (ZMod m)=>q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [q254]; simp
def lift (m : ℕ) (x:Quaternion (ZMod m)):Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩
@[simp] lemma red_lift (m : ℕ) (x:Quaternion (ZMod m)):red m (lift m x)=x:=by
  change q33 m (lift m x)=x
  apply QuaternionAlgebra.ext<;>dsimp only [q33,lift]<;>simp
lemma q226 {m : ℕ} [NeZero m] (hm:Odd m) (x:Quaternion (ZMod m)) :
    normSq (lift m x)< (m:ℤ)^2:=by
  have hn:0<(m:ℤ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a:ZMod m):4*a.valMinAbs^2< (m:ℤ)^2:=by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm':=hm
    rcases hm' with ⟨k,hk⟩
    have hu2:a.valMinAbs*2< (m:ℤ):=by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl]:0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]
lemma q405 (x:Quaternion ℤ) (h:Even (normSq x)) :
    ∃ r:Quaternion ℤ,normSq r=2∧red 2 (x*r)=0:=by
  let i:Quaternion ℤ := ⟨1,1,0,0⟩
  let j:Quaternion ℤ := ⟨1,0,1,0⟩
  let k:Quaternion ℤ := ⟨1,0,0,1⟩
  have ee:normSq (red 2 x)=0:=by rw [←q75]; exact h.intCast_zmod_two
  letI:DecidableEq (Quaternion (ZMod 2)):=(Quaternion.equivProd _).decidableEq
  have claim:∀ w:Quaternion (ZMod 2),normSq w=0 →
      w*red 2 i=0∨w*red 2 j=0∨w*red 2 k=0:=by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide,by simpa using h⟩
  · exact ⟨j,by decide,by simpa using h⟩
  · exact ⟨k,by decide,by simpa using h⟩
theorem q389 {p : ℕ} (hp:p.Prime) (ho:p≠2) (S:Set (Quaternion (ZMod p)))
    (hS:∀ a∈S,∀ b,a*b∈S)
    (hSc:∀ (r:ZMod p) a,a∈S→ r • a∈S)
    (hzero:∀ a∈S,normSq a=0) (hne:∃ a∈S,a≠0) :
    ∃ q:Quaternion ℤ,normSq q=p∧red p q∈S:=by
  classical
  letI:Fact p.Prime:=⟨hp⟩
  have hodd:=hp.odd_of_ne_two ho
  have initial:∃ m : ℕ,0< m∧m< p∧∃ x:Quaternion ℤ,normSq x=(m:ℤ)*p∧red p x∈S:=by
    obtain ⟨a,ha,ha0⟩ := hne
    let x:=lift p a
    have hr:red p x=a:=red_lift p a
    have hd:(p:ℤ)∣normSq x:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [q75,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx:0< normSq x:=(normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he=>ha0 (by rw [←hr,he,map_zero])))
    have hpos:0< v:=pos_of_mul_pos_right (hv ▸ hx) (by positivity:(0:ℤ)≤ p)
    have hlt:=q226 hodd a
    change normSq x< (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have:=lt_of_mul_lt_mul_left hlt (by positivity:(0:ℤ)≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1:m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm:1< m:=by omega
  have hp0:(0:ℤ)< p:=by exact_mod_cast hp.pos
  have hm0':(0:ℤ)< m:=by exact_mod_cast hm0
  have preserve {d : ℕ} (hd:0< d) (hdp:d< p) {r y:Quaternion ℤ}
      (hy:x*r=(d:ℤ) • y):red p y∈S:=by
    have hd0:(d:ZMod p)≠0:=fun hh =>
      have hh':=(ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs:=hS _ hxs (red p r)
    rw [←map_mul,hy,q254] at hs
    have:=hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he:Even m
  · obtain ⟨u,hu⟩ := he
    have hx2:Even (normSq x):=by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩):Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := q405 x hx2
    obtain ⟨y,hy⟩ := (q56 2 _).mp hr0
    have hnorm:=congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu':(m:ℤ)=u+u:=by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd:=Nat.not_even_iff_odd.mp he
    letI:NeZero m:=⟨hm0.ne'⟩
    let r:=lift m (red m x)
    have hr:red m r=red m x:=red_lift m _
    have hm_norm:((normSq x:ℤ):ZMod m)=0:=by simp [hx]
    have hd:(m:ℤ)∣normSq r:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [q75,hr,←q75]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0:r≠0:=by
      intro hz
      have hz':red m x=0:=by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (q56 m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv:(m:ℤ)∣p:=⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b:=(p:ℤ))
        nlinarith [hx]⟩
      have hdvd:m∣p:=by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee<;>omega
    have hupos:0< u:=pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless:=q226 hmOdd (red m x)
    change normSq r< (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt:=lt_of_mul_lt_mul_left hless hm0'.le
    have hz:red m (x*star r)=0:=by
      rw [map_mul,q253,hr,self_mul_star,←q75,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (q56 m _).mp hz
    have hnorm:=congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b:=normSq y)
    linear_combination -hnorm
end q26
end
section
namespace q43
open Matrix
abbrev Mat (p : ℕ):=Matrix (Fin 2) (Fin 2) (ZMod p)
def vec {p : ℕ}:Option (ZMod p)→ Fin 2→ ZMod p
  | none => ![0,1]
  | some r => ![1,r]
def invariant {p : ℕ} (W:Mat p):Option (ZMod p)→ Prop
  | none=>W 0 1=0
  | some r=>W 1 0+W 1 1*r=r*(W 0 0+W 0 1*r)
instance {p : ℕ} [NeZero p] (W:Mat p) (l:Option (ZMod p)):Decidable (invariant W l):=by
  cases l<;>unfold invariant<;>infer_instance
theorem invariant_iff {p : ℕ} (W:Mat p) (l:Option (ZMod p)):invariant W l ↔
    ∃ k:ZMod p,W.mulVec (vec l)=k • vec l:=by
  cases l with
  | none =>
    constructor
    · intro h
      refine ⟨W 1 1,?_⟩
      ext i
      fin_cases i<;>simp_all [vec,invariant,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
    · rintro ⟨k,h⟩
      simpa [vec,invariant,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail] using congrFun h 0
  | some r =>
    constructor
    · intro h
      refine ⟨W 0 0+W 0 1*r,?_⟩
      ext i
      fin_cases i<;>simp_all [vec,invariant,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,mul_comm]
    · rintro ⟨k,h⟩
      have h0:=congrFun h 0
      have h1:=congrFun h 1
      simp [vec,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail] at h0 h1
      rw [← h0] at h1
      simpa [invariant,mul_comm] using h1
theorem q216 {p : ℕ} [Fact p.Prime] (hp:p≠2) (W:Mat p)
    (ht:W.trace=0) :
    ((Finset.univ.filter (invariant W)).card : ℤ) =
      if W=0 then (p : ℤ)+1 else 1+quadraticChar (ZMod p) (-W.det):=by
  classical
  have hc:ringChar (ZMod p)≠2:=by simpa only [ZMod.ringChar_zmod_n] using hp
  have h2:(2:ZMod p)≠0:=by
    change ((2 : ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h=>hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  by_cases hW:W=0
  · subst W
    have hall:(Finset.univ.filter (invariant (0:Mat p)))=Finset.univ:=by
      ext l
      cases l<;>simp [invariant]
    simp [hall,ZMod.card]
  rw [if_neg hW]
  have hd:W 1 1 = -W 0 0:=by
    rw [Matrix.trace_fin_two] at ht
    linear_combination ht
  have hdet : -W.det=(W 0 0)^2+W 0 1*W 1 0:=by
    rw [Matrix.det_fin_two,hd]
    ring
  by_cases hb:W 0 1=0
  · rw [hdet,hb,zero_mul,add_zero]
    by_cases ha:W 0 0=0
    · have hc':W 1 0≠0:=by
        intro h
        apply hW
        ext i j
        fin_cases i<;>fin_cases j<;>simp_all
      have heq:Finset.univ.filter (invariant W)={none}:=by
        ext l
        cases l<;>simp [invariant,hb,hd,ha,hc']
      simp [heq,ha]
    · have hden:=mul_ne_zero h2 ha
      set r:ZMod p:=W 1 0/(2*W 0 0) with hr
      have hi (s:ZMod p):invariant W (some s)↔s=r:=by
        change W 1 0+W 1 1*s=s*(W 0 0+W 0 1*s)↔_
        rw [hd,hb,zero_mul,add_zero,hr,eq_div_iff hden]
        constructor<;>intro h<;>linear_combination -h
      have heq:Finset.univ.filter (invariant W)={none,some r}:=by
        ext l
        cases l with
        | none=>simp [invariant,hb]
        | some s=>simpa using hi s
      simp [heq,quadraticChar_sq_one' ha]
  · have hi (r:ZMod p):invariant W (some r)↔(W 0 1*r+W 0 0)^2 = -W.det:=by
      change W 1 0+W 1 1*r=r*(W 0 0+W 0 1*r)↔_
      rw [hd,hdet]
      constructor
      · intro h
        linear_combination -W 0 1*h
      · intro h
        have e:W 0 1*(W 1 0 + -W 0 0*r-r*(W 0 0+W 0 1*r))=0:=by
          linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hb)
    have hcard:(Finset.univ.filter (invariant W)).card =
        {x:ZMod p | x^2 = -W.det}.toFinset.card:=by
      apply Finset.card_nbij' (fun l=>W 0 1*l.getD 0+W 0 0)
        (fun s=>some ((s-W 0 0)/W 0 1))
      · intro l hl
        cases l with
        | none=>simp [invariant,hb] at hl
        | some r=>simpa using (hi r).mp (Finset.mem_filter.mp hl).2
      · intro s hs
        have hs':s^2 = -W.det:=by simpa using hs
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi _).mpr ?_⟩
        have h:W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s:=by field_simp; ring
        rw [h,hs']
      · intro l hl
        cases l with
        | none=>simp [invariant,hb] at hl
        | some r=>simp [hb]
      · intro s _
        change W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s
        field_simp
        ring
    rw [hcard,quadraticChar_card_sqrts hc,add_comm]
end q43
end
section
namespace q26
open Matrix Quaternion
variable {p : ℕ} [Fact p.Prime]
structure Model (p : ℕ) where
  f:Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x):(f x).det=normSq x
  trace (x):(f x).trace=2*x.re
  bar (x):f (star x)=(f x).adjugate
  smul (t:ZMod p) (x):f (t • x)=t • f x
noncomputable def localModel (hp:p≠2):Model p:=Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := q380 p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (q54 a b hab) (q435 a b hab h2),q434 a b hab,
    q412 a b hab,q426 a b hab,fun t x=>by
      change matrixOf a b (t • x)=t • matrixOf a b x
      ext i j; fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring⟩
variable (M:Model p)
def residue:Quaternion ℤ →+* M2 (ZMod p):=M.f.toRingHom.comp (red p)
lemma residue_zero (x:Quaternion ℤ):residue M x=0↔red p x=0 :=
  M.f.map_eq_zero_iff
lemma q227 (x:Quaternion ℤ):residue M (star x)=(residue M x).adjugate:=by
  change M.f (red p (star x))=_
  rw [q253,M.bar]
  rfl
lemma q111 (x:Quaternion ℤ):(residue M x).det=(normSq x : ℤ) :=
  (M.det _).trans (q75 p x).symm
lemma q137 {x:Quaternion ℤ} (hx:normSq x=p):residue M x≠0:=by
  intro h
  obtain ⟨v,hv⟩ := (q56 p x).mp ((residue_zero M x).mp h)
  have pp:=Fact.out (p:=p.Prime)
  have hh:=congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq:=mul_left_cancel₀ (by exact_mod_cast pp.ne_zero:(p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd:(p:ℤ)∣1:=⟨_,eq⟩
  have hdn:p∣1:=by exact_mod_cast hd
  exact pp.not_dvd_one hdn
lemma q217 (hp:p≠2) (l:Option (ZMod p)) :
    ∃ x:Quaternion ℤ,normSq x=p∧q22 l (residue M x):=by
  let S:={a:Quaternion (ZMod p) | q22 l (M.f a)}
  apply q389 Fact.out hp S
  · intro a ha b; change q22 l (M.f (a*b)); rw [map_mul]; exact q90 ha _
  · intro r a ha; change q22 l (M.f (r • a)); rw [M.smul]; exact q436 ha _
  · intro a ha; rw [←M.det]; exact q451 ha
  · let B:M2 (ZMod p):=vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change q22 l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l<;>intro j<;>fin_cases j<;>simp [B,vecMulVec,direction]
    · intro h
      have:=congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none=>simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p)=>m 1 0) this
      | some r=>simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p)=>m 0 0) this
lemma q70 (d : ℤ) (hd:d≠0) {x y:Quaternion ℤ} (h:d • x=d • y):x=y:=by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)
lemma q232 {q w:Quaternion ℤ} (hq:normSq q=p) {l:Option (ZMod p)}
    (hl:q22 l (residue M q)) (hw:q22 l (residue M w)) :
    ∃ x,w=q*x:=by
  have hz:=(q210 (q137 M hq) hl (residue M w)).mpr hw
  rw [←q227,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (q56 p _).mp hz
  refine ⟨x,?_⟩
  apply q70 (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
  have he:=congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he
lemma q397 {q w:Quaternion ℤ} (hq:normSq q=p) (hw:normSq w=p)
    {l:Option (ZMod p)} (hl:q22 l (residue M q)) :
    q22 l (residue M w)↔∃ u:Quaternion ℤ,normSq u=1∧w=q*u:=by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := q232 M hq hl hh
    have h:=hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero:(p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact q90 hl _
lemma q364 {l:Option (ZMod p)} {A:M2 (ZMod p)} (hn:A≠0) (hl:q22 l A)
    (W:M2 (ZMod p)):A.adjugate*W*A=0↔q43.invariant W l:=by
  rw [mul_assoc,q210 hn hl]
  obtain ⟨i,hi⟩ : ∃ i,rowOf l A i≠0:=by
    by_contra! hh
    have hr:rowOf l A=0:=funext hh
    have h:=q107 hl
    rw [hr,vecMulVec_zero] at h
    exact hn h.symm
  cases l with
  | none =>
    change ∀ j,A 0 j=0 at hl
    change A 1 i≠0 at hi
    change (∀ j,(W*A) 0 j=0)↔W 0 1=0
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,mul_zero,zero_add]
    exact ⟨fun h=>(mul_eq_zero.mp (h i)).resolve_right hi,by rintro h j; simp [h]⟩
  | some a =>
    change ∀ j,A 1 j=a*A 0 j at hl
    change A 0 i≠0 at hi
    change (∀ j,(W*A) 1 j=a*(W*A) 0 j)↔W 1 0+W 1 1*a=a*(W 0 0+W 0 1*a)
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,←mul_assoc,←add_mul]
    exact ⟨fun h=>mul_right_cancel₀ hi (by simpa [mul_assoc] using h i),
      fun h j=>by rw [h,mul_assoc]⟩
end q26
end
section
namespace q26
open Finset Quaternion
variable {p : ℕ} [Fact p.Prime] (M:Model p)
lemma q149 {q:q24} (hq:normSq q=p):∃! l,q22 l (residue M q):=by
  apply line_unique _ (q137 M hq)
  rw [q111,hq]
  simp
noncomputable def classOf (q:q24):Option (ZMod p) :=
  if h:normSq q=p then (q149 M h).exists.choose else none
lemma q108 {q:q24} (hq:normSq q=p) (l:Option (ZMod p)) :
    classOf M q=l↔q22 l (residue M q):=by
  rw [classOf,dif_pos hq]
  have h:=(q149 M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h'=>(q149 M hq).unique h h'
lemma q371:(q53 1).card=8:=by decide
lemma q211 (hp:p≠2) (l:Option (ZMod p)) :
    ((q53 p).filter (fun q=>classOf M q=l)).card=8:=by
  classical
  obtain ⟨q,hq,hl⟩ := q217 M hp l
  rw [←q371]
  symm
  apply card_nbij (fun u=>q*u)
  · intro u hu
    have hu':=mem_quatShell.mp hu
    have hqu:normSq (q*u)=p:=by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(q108 M hqu l).mpr ?_⟩
    rw [map_mul]
    exact q90 hl _
  · intro u hu v hv h
    apply q70 (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he:=congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩ := mem_filter.mp hw
    have hn':=mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩ := (q397 M hq hn' hl).mp ((q108 M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩
lemma q390 (hp:p≠2) (L:Finset (Option (ZMod p))) :
    ((q53 p).filter (fun q=>classOf M q∈L)).card=8*L.card:=by
  classical
  have h:=Finset.sum_fiberwise_eq_sum_filter (q53 p) L (classOf M) (fun _ =>(1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [q211 M hp,mul_comm] using h.symm
end q26
end
section
namespace q26
open Finset Quaternion
open scoped Classical
noncomputable section
lemma q212 {q u v:q24} (hq:normSq q≠0) (h:q*u=q*v):u=v:=by
  apply q70 (normSq q) hq
  have he:=congrArg (star q * ·) h
  simpa only [←mul_assoc,star_mul_self,coe_mul_eq_smul] using he
end
end q26
end
namespace q44
open Finset Quaternion q26
open scoped Classical
private noncomputable def pureShell (n : ℕ):=(q53 n).filter (fun x=>x.re=0)
private noncomputable def primitive (p n : ℕ):=(pureShell n).filter (fun x=>red p x≠0)
private lemma q438 (q x:q24) (hx:x.re=0):(star q*x*q).re=0:=by
  have cyc (a b:q24):(a*b).re=(b*a).re:=by simp only [Quaternion.re_mul]; ring
  rw [cyc,←mul_assoc,self_mul_star,coe_mul_eq_smul,Quaternion.re_smul,hx,smul_zero]
private lemma q427 (q:q24) (hq:normSq q≠0):Function.Injective
    (fun x:q24=>star q*x*q):=by
  intro x y he
  have he':=congrArg star he
  simp only [star_mul,star_star] at he'
  have h1:=q212 (q:=star q) (by rwa [normSq_star]) he'
  have h2:=congrArg star h1
  simp only [star_mul,star_star] at h2
  exact q212 (by rwa [normSq_star]) h2
private lemma q113 {p n : ℕ} {x:q24} (hx:x∈primitive p n) :
    normSq x=n∧x.re=0∧red p x≠0:=by
  obtain ⟨h,hp⟩ := mem_filter.mp hx
  obtain ⟨h,hr⟩ := mem_filter.mp h
  exact ⟨mem_quatShell.mp h,hr,hp⟩
private lemma q218 {p n k : ℕ} [Fact p.Prime] (hp:p≠2) (M:Model p)
    (hk:∀ x∈primitive p n,k ≤
      (univ.filter (fun l=>¬ q43.invariant (residue M x) l)).card) :
    k*(primitive p n).card≤ (primitive p (p^2*n)).card:=by
  classical
  let D:=primitive p n
  let S:=primitive p (p^2*n)
  let Q:=q53 p
  let f:=fun t:q24×q24=>star t.2*t.1*t.2
  let G:=(D ×ˢ Q).filter (fun t=>red p (f t)≠0)
  have hq {q:q24} (hq:q∈Q):=mem_quatShell.mp hq
  have near {x q:q24} (hh:q∈Q):red p (star q*x*q)≠0 ↔
      ¬q43.invariant (residue M x) (classOf M q):=by
    apply not_congr
    rw [←residue_zero M,map_mul,map_mul,q227]
    exact q364 (q137 M (hq hh)) ((q108 M (hq hh) _).mp rfl) _
  have lower:8*k*D.card≤ G.card:=by
    have fibers (x:q24) (hx:x∈D) :
        8*k≤ (Q.filter (fun q=>red p (star q*x*q)≠0)).card:=by
      let L:=univ.filter (fun l=>¬ q43.invariant (residue M x) l)
      have e:Q.filter (fun q=>red p (star q*x*q)≠0) =
          Q.filter (fun q=>classOf M q∈L):=by
        ext q
        simp only [mem_filter,L,mem_univ,true_and]
        exact and_congr_right (fun hh=>near hh)
      rw [e,q390 M hp]
      exact Nat.mul_le_mul_left _ (hk x hx)
    calc 8*k*D.card = ∑ x∈D,8*k:=by simp [Nat.mul_comm]
         _ ≤ ∑ x∈D,(Q.filter (fun q=>red p (star q*x*q)≠0)).card :=
           sum_le_sum fibers
         _ =G.card:=by simp only [G,card_filter,sum_product,f]
  have maps:(G:Set _).MapsTo f S:=by
    rintro ⟨x,q⟩ h
    obtain ⟨h,hn⟩ := mem_filter.mp h
    obtain ⟨hx,hp⟩ := mem_product.mp h
    obtain ⟨h1,h2,h3⟩ := q113 hx
    apply mem_filter.mpr ⟨mem_filter.mpr ⟨mem_quatShell.mpr ?_,q438 q x h2⟩,hn⟩
    simp only [f,map_mul,normSq_star,hq hp,h1,Nat.cast_mul,Nat.cast_pow]
    ring
  have upper:G.card≤ 8*S.card:=by
    rw [card_eq_sum_card_fiberwise maps]
    calc _ ≤ ∑ y∈S,8:=by
           apply sum_le_sum
           intro y hy
           obtain ⟨yn,yr,yp⟩ := q113 hy
           have nz:residue M y≠0:=fun e=>yp ((residue_zero M y).mp e)
           have det:(residue M y).det=0:=by rw [q111,yn]; simp
           obtain ⟨l,hl,hu⟩ := line_unique _ nz det
           rw [← q211 M hp l]
           apply card_le_card_of_injOn (fun t:q24×q24=>star t.2)
           · rintro ⟨x,q⟩ hh
             obtain ⟨h,he⟩ := mem_filter.mp hh
             obtain ⟨hs,_⟩ := mem_filter.mp h
             have hq':=hq (mem_product.mp hs).2
             have hstar:normSq (star q)=p:=by rwa [normSq_star]
             have hc:=(q108 M hstar _).mp rfl
             refine mem_filter.mpr ⟨mem_quatShell.mpr hstar,hu _ ?_⟩
             rw [← he]
             change q22 _ (residue M (star q*x*q))
             rw [map_mul,map_mul]
             exact q90 (q90 hc _) _
           · rintro ⟨x,q⟩ hx ⟨z,q'⟩ hz he
             have eq:q=q':=star_injective he
             subst q'
             obtain ⟨h,hf⟩ := mem_filter.mp hx
             obtain ⟨hd,_⟩ := mem_filter.mp h
             have hq':=hq (mem_product.mp hd).2
             have q0:normSq q≠0:=by
               rw [hq']
               exact_mod_cast (Fact.out:p.Prime).ne_zero
             exact Prod.ext (q427 q q0 (hf.trans (mem_filter.mp hz).2.symm)) rfl
         _ =8*S.card:=by simp [Nat.mul_comm]
  have e:=lower.trans upper
  rw [Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (by decide:0< 8)
private lemma q391 {p n : ℕ} [Fact p.Prime] (hp:p≠2) (hd:p∣n) :
    p*(primitive p n).card≤ (primitive p (p^2*n)).card:=by
  let M:=localModel hp
  apply q218 hp M
  intro x hx
  obtain ⟨hn,hr,hnz⟩ := q113 hx
  have nz:residue M x≠0:=fun e=>hnz ((residue_zero M x).mp e)
  have tr:(residue M x).trace=0:=by
    rw [show residue M x=M.f (red p x) by rfl,M.trace]
    change 2*(x.re:ZMod p)=0
    rw [hr]
    simp
  have hd':(residue M x).det=0:=by
    rw [q111,hn,Int.cast_natCast,ZMod.natCast_eq_zero_iff]
    exact hd
  have h:=q43.q216 hp _ tr
  rw [if_neg nz,hd'] at h
  simp at h
  have hs:=card_filter_add_card_filter_not (s:=univ) (q43.invariant (residue M x))
  simp only [card_univ,Fintype.card_option,ZMod.card] at hs
  omega
end q44
namespace q44
open Finset Quaternion q26
open scoped Classical
private def q55 (n : ℕ) :=
  ((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter
    (fun v : ℕ×ℕ×ℕ => v.1^2+v.2.1^2+v.2.2^2=n)
private lemma q164 {n a b c : ℕ}:(a,b,c)∈q55 n↔a^2+b^2+c^2=n:=by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨?_,h⟩
    simp only [mem_product,mem_range]
    constructor
    · nlinarith [Nat.le_self_pow (by decide:2≠0) a]
    constructor<;>nlinarith [Nat.le_self_pow (by decide:2≠0) b,
      Nat.le_self_pow (by decide:2≠0) c]
private lemma all_pos {n a b c : ℕ} (hm:n%4=3) (h:a^2+b^2+c^2=n) :
    0< a∧0< b∧0< c:=by
  have sq (j : ℕ):j^2%4≤ 1:=by
    rw [Nat.pow_mod]
    have bound:=Nat.mod_lt j (by decide:0< 4)
    interval_cases j%4<;>decide
  have hh:=congrArg (·%4) h
  have ha:=sq a
  have hb:=sq b
  have hc:=sq c
  by_contra! bad
  rcases Nat.eq_zero_or_pos a with rfl|pa
  · simp at hh
    omega
  rcases Nat.eq_zero_or_pos b with rfl|pb
  · simp at hh
    omega
  have ez:c=0:=by omega
  subst c
  simp at hh
  omega
private def enc (b:Bool) (a : ℕ) : ℤ := if b then -(a:ℤ) else a
private lemma q465 (b:Bool) (a : ℕ):(enc b a)^2=(a:ℤ)^2:=by
  cases b<;>simp [enc]
private lemma q457 (b:Bool) (a : ℕ):(enc b a).natAbs=a:=by
  cases b<;>simp [enc]
private lemma q413 (a : ℤ):enc (decide (a<0)) a.natAbs=a:=by
  by_cases h:a< 0
  · simp [enc,h,abs_of_neg h]
  · simp [enc,h,abs_of_nonneg (le_of_not_gt h)]
private lemma q158 (b:Bool) {a : ℕ} (h:0< a):decide (enc b a< 0)=b:=by
  cases b<;>simp [enc,h]
private lemma q87 {n : ℕ} (hn:n%4=3) :
    (pureShell n).card=8*(q55 n).card:=by
  let S:=q55 n ×ˢ (univ:Finset (Bool×Bool×Bool))
  let f (z:(ℕ×ℕ×ℕ)×(Bool×Bool×Bool)):q24 :=
    ⟨0,enc z.2.1 z.1.1,enc z.2.2.1 z.1.2.1,enc z.2.2.2 z.1.2.2⟩
  let g (q:q24):=((q.imI.natAbs,q.imJ.natAbs,q.imK.natAbs),
    (decide (q.imI<0),decide (q.imJ<0),decide (q.imK<0)))
  have eq:S.card=(pureShell n).card:=by
    apply card_nbij' f g
    · rintro ⟨⟨a,b,c⟩,i,j,k⟩ h
      have he:=q164.mp (mem_product.mp h).1
      refine mem_filter.mpr ⟨mem_quatShell.mpr ?_,rfl⟩
      simp only [f,normSq_mk,zero_pow (by decide:2≠0),zero_add,q465]
      exact_mod_cast he
    · intro q h
      obtain ⟨hq,hr⟩ := mem_filter.mp h
      have he:=mem_quatShell.mp hq
      rw [Quaternion.normSq_def',hr,zero_pow (by decide:2≠0),zero_add] at he
      refine mem_product.mpr ⟨q164.mpr ?_,mem_univ _⟩
      exact_mod_cast (show ((q.imI.natAbs:ℤ)^2+(q.imJ.natAbs:ℤ)^2+(q.imK.natAbs:ℤ)^2)=(n:ℤ) by
        simpa only [Int.natCast_natAbs,sq_abs] using he)
    · rintro ⟨⟨a,b,c⟩,i,j,k⟩ h
      have hh:=all_pos hn (q164.mp (mem_product.mp h).1)
      simp only [g,f,q457,q158 _ hh.1,q158 _ hh.2.1,q158 _ hh.2.2]
    · intro q h
      obtain ⟨_,hr⟩ := mem_filter.mp h
      apply QuaternionAlgebra.ext<;>simp [f,g,hr,q413]
  rw [←eq,card_product]
  simp [Nat.mul_comm]
private lemma scaled {p n : ℕ} (hp:0< p) :
    (primitive p (p^2*n)).card+(pureShell n).card=(pureShell (p^2*n)).card:=by
  classical
  have pp:(p:ℤ)≠0:=by exact_mod_cast hp.ne'
  have bij:(pureShell n).card=
      ((pureShell (p^2*n)).filter (fun q=>red p q=0)).card:=by
    apply card_nbij (fun x:q24=>(p:ℤ) • x)
    · intro x hx
      obtain ⟨hq,hr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_quatShell.mpr (by
        rw [norm_smul,mem_quatShell.mp hq]; push_cast; rfl),by rw [Quaternion.re_smul,hr,smul_zero]⟩,
        (q56 p _).mpr ⟨x,rfl⟩⟩
    · intro x hx y hy h
      exact q70 _ pp h
    · intro q h
      obtain ⟨hh,h0⟩ := mem_filter.mp h
      obtain ⟨x,rfl⟩ := (q56 p _).mp h0
      obtain ⟨hq,hr⟩ := mem_filter.mp hh
      have he:=mem_quatShell.mp hq
      rw [norm_smul,Nat.cast_mul,Nat.cast_pow] at he
      have ex:=mul_left_cancel₀ (pow_ne_zero 2 pp) he
      change (p:ℤ)*x.re=0 at hr
      exact ⟨x,mem_filter.mpr ⟨mem_quatShell.mpr ex,(mul_eq_zero.mp hr).resolve_left pp⟩,rfl⟩
  rw [bij,Nat.add_comm]
  exact card_filter_add_card_filter_not (s:=pureShell (p^2*n)) (fun q=>red p q=0)
end q44
namespace q44
open Finset Quaternion q26
open scoped Classical
private lemma odd_scale {p n : ℕ} (hp:p%2=1) (hn:n%4=3):(p^2*n)%4=3:=by
  have h:p%4=1∨p%4=3:=by omega
  rw [Nat.mul_mod,Nat.pow_mod]
  rcases h with h|h<;>rw [h,hn]<;>decide
end q44
open q44 Finset Quaternion q26
open scoped Classical
private theorem q237:OMA.q48.H4:=by
  intro p n hp ho hn
  letI:Fact p.Prime:=⟨hp⟩
  have hn4:n%4=3:=by omega
  have h2:=odd_scale ho hn4
  have he:p^2*(p^2*n)=p^4*n:=by ring
  have h4:=odd_scale ho h2
  rw [he] at h4
  have hl:=q391 (p:=p) (n:=p^2*n) (by omega) (by exact ⟨p*n,by ring⟩)
  have s1:=scaled (n:=n) hp.pos
  have s2:=scaled (n:=p^2*n) hp.pos
  rw [he] at hl s2
  have cb:(p+1)*(pureShell (p^2*n)).card ≤
      (pureShell (p^4*n)).card+p*(pureShell n).card:=by
    have e:=congrArg (fun a : ℕ => p*a) s1
    rw [Nat.mul_add] at e
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [q87 h2,q87 h4,q87 hn4] at cb
  change (p+1)*(q55 (p^2*n)).card≤ (q55 (p^4*n)).card+p*(q55 n).card
  nlinarith only [cb]
end
section
namespace q44
open Finset Quaternion q26
open scoped Classical
private lemma q406 {p n : ℕ} [Fact p.Prime] (hp:p≠2) :
    (p-1)*(primitive p n).card≤ (primitive p (p^2*n)).card:=by
  let M:=localModel hp
  apply q218 hp M
  intro x hx
  obtain ⟨hn,hr,hnz⟩ := q113 hx
  have nz:residue M x≠0:=fun e=>hnz ((residue_zero M x).mp e)
  have tr:(residue M x).trace=0:=by
    rw [show residue M x=M.f (red p x) by rfl,M.trace]
    change 2*(x.re:ZMod p)=0
    rw [hr]
    simp
  have h:=q43.q216 hp _ tr
  rw [if_neg nz] at h
  let d := -(residue M x).det
  have ch:quadraticChar (ZMod p) d≤ 1:=by
    by_cases h0:d=0
    · simp [h0,quadraticChar_zero]
    · rcases quadraticChar_dichotomy h0 with hh|hh<;>omega
  have hs:=card_filter_add_card_filter_not (s:=univ) (q43.invariant (residue M x))
  simp only [card_univ,Fintype.card_option,ZMod.card] at hs
  dsimp [d] at ch
  omega
end q44
open q44 Finset Quaternion q26
open scoped Classical
private theorem q238:OMA.q48.H3:=by
  intro p n hp ho hn hn2
  letI:Fact p.Prime:=⟨hp⟩
  have hn4:n%4=3:=by omega
  have h2:=odd_scale ho hn4
  have hl:=q406 (p:=p) (n:=n) (by omega)
  have hs:=scaled (n:=n) hp.pos
  have all:primitive p n=pureShell n:=by
    apply filter_true_of_mem
    intro x hx hz
    obtain ⟨v,hh⟩ := (q56 p x).mp hz
    have h:=mem_quatShell.mp (mem_filter.mp hx).1
    rw [hh,norm_smul] at h
    have:(p:ℤ)^2∣(n:ℤ):=⟨normSq v,h.symm⟩
    exact hn2 (by exact_mod_cast this)
  rw [all] at hl
  have pe:p=p-1+1:=by have:=hp.pos; omega
  have cb:p*(pureShell n).card≤ (pureShell (p^2*n)).card:=by
    calc p*(pureShell n).card=(p-1)*(pureShell n).card+(pureShell n).card:=by
           conv_lhs=>rw [pe,Nat.add_mul,Nat.one_mul]
         _ ≤ _ :=by omega
  rw [q87 hn4,q87 h2] at cb
  change p*(q55 n).card≤ (q55 (p^2*n)).card
  nlinarith only [cb]
end
section
namespace q23
open Quaternion Finset q26
abbrev Q:=Quaternion ℤ
lemma odd_divisor (n : ℕ) (hn:0<n) (ho:n%2=1) (w:Q) (hd:(n:ℤ)∣normSq w) :
    ∃ q d:Q,normSq q=n∧w=q*d:=by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases one:n=1
    · subst n; exact ⟨1,w,by simp,by simp⟩
    let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime one
    obtain ⟨m,hm⟩ := Nat.minFac_dvd n
    change n=p*m at hm
    have op:p≠2:=by rintro eq; rw [hm,eq] at ho; omega
    have mp:0< m:=by
      by_contra! h
      have ez:m=0:=by omega
      rw [ez,mul_zero] at hm
      omega
    have lt:m< n:=hm ▸ (by have h:=hp.two_le; nlinarith [Nat.mul_le_mul_right m h])
    have om:m%2=1:=by
      by_contra h
      obtain ⟨u,e⟩ : 2∣m:=by omega
      rw [hm,e,show p*(2*u)=2*(p*u) by ring] at ho
      omega
    let:Fact p.Prime:=⟨hp⟩
    let M:=localModel op
    have dp:(p:ℤ)∣normSq w:=dvd_trans (by exact_mod_cast (show p∣n from ⟨m,hm⟩)) hd
    have det0:(residue M w).det=0:=(q111 M w).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dp)
    have line:∃ l,q22 l (residue M w):=by
      by_cases hz:residue M w=0
      · exact ⟨none,by rw [hz]; intro j; rfl⟩
      · exact (line_unique _ hz det0).exists
    obtain ⟨l,hl⟩ := line
    obtain ⟨u,hu,ul⟩ := q217 M op l
    obtain ⟨v,ev⟩ := q232 M hu ul hl
    have dm:(m:ℤ)∣normSq v:=by
      obtain ⟨k,hk⟩ := hd
      rw [ev,map_mul,hu,hm,Nat.cast_mul,mul_assoc] at hk
      exact ⟨k,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero:(p:ℤ)≠0) hk⟩
    obtain ⟨q,d,hq,eq⟩ := ih m lt mp om v dm
    exact ⟨u*q,d,by rw [map_mul,hu,hq,hm,Nat.cast_mul],by rw [ev,eq,mul_assoc]⟩
def primitive (v:Q):Prop:=∃ i j k : ℤ,i*v.imI+j*v.imJ+k*v.imK=1
lemma q392 {a b c s : ℕ} (hs:Squarefree s) (h:a^2+b^2+c^2=s) :
    primitive ⟨0,a,b,c⟩ := by
  let d:=(a.gcd b).gcd c
  have da:d∣a:=(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have db:d∣b:=(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have dc:d∣c:=Nat.gcd_dvd_right _ _
  have dd:d=1:=Nat.isUnit_iff.mp (hs d (by
    obtain ⟨x,hx⟩ := da; obtain ⟨y,hy⟩ := db; obtain ⟨z,hz⟩ := dc
    exact ⟨x^2+y^2+z^2,by rw [←h,hx,hy,hz]; ring⟩))
  have e:=Nat.gcd_eq_gcd_ab (a.gcd b) c
  change (d:ℤ)=_ at e
  rw [dd,Nat.cast_one,Nat.gcd_eq_gcd_ab a b] at e
  refine ⟨a.gcdA b*(a.gcd b).gcdA c,a.gcdB b*(a.gcd b).gcdA c,(a.gcd b).gcdB c,?_⟩
  dsimp
  linear_combination -e
lemma q398 {v w:Q} (pv:primitive v) (v0:v.re=0) (comm:w*v=v*w)
    (lt:normSq w< normSq v):w=(w.re:Q):=by
  obtain ⟨i,j,k,bez⟩ := pv
  let t:=i*w.imI+j*w.imJ+k*w.imK
  have ex:=congrArg QuaternionAlgebra.imI comm
  have ey:=congrArg QuaternionAlgebra.imJ comm
  have ez:=congrArg QuaternionAlgebra.imK comm
  simp only [Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,v0,mul_zero,zero_mul] at ex ey ez
  have ix:w.imJ*v.imK=w.imK*v.imJ:=by linarith only [ex]
  have iy:w.imK*v.imI=w.imI*v.imK:=by linarith only [ey]
  have iz:w.imI*v.imJ=w.imJ*v.imI:=by linarith only [ez]
  have px:w.imI=t*v.imI:=by dsimp [t]; linear_combination -w.imI*bez+j*iz-k*iy
  have py:w.imJ=t*v.imJ:=by dsimp [t]; linear_combination -w.imJ*bez+k*ix-i*iz
  have pz:w.imK=t*v.imK:=by dsimp [t]; linear_combination -w.imK*bez+i*iy-j*ix
  have ht:t=0:=by
    by_contra nz
    have one:1≤ t^2:=by have:0<t^2:=sq_pos_of_ne_zero nz; omega
    rw [Quaternion.normSq_def' w,Quaternion.normSq_def' v,v0,px,py,pz] at lt
    have hh:=mul_le_mul_of_nonneg_right one (show 0≤ v.imI^2+v.imJ^2+v.imK^2 by positivity)
    nlinarith only [lt,hh,sq_nonneg w.re]
  rw [ht,zero_mul] at px py pz
  apply Quaternion.ext<;>simp [px,py,pz]
lemma q159 {v q d r:Q} {b n k : ℤ} (pv:primitive v) (hd:(b:Q)+v=q*d)
    (he:k • q=n • r):n∣k:=by
  have eq:=congrArg (fun x:Q=>x*d) he
  change (k • q)*d=(n • r)*d at eq
  rw [smul_mul_assoc,smul_mul_assoc,←hd] at eq
  obtain ⟨i,j,l,h⟩ := pv
  let z:=r*d
  have e1:=congrArg QuaternionAlgebra.imI eq
  have e2:=congrArg QuaternionAlgebra.imJ eq
  have e3:=congrArg QuaternionAlgebra.imK eq
  change k*(0+v.imI)=n*z.imI at e1
  change k*(0+v.imJ)=n*z.imJ at e2
  change k*(0+v.imK)=n*z.imK at e3
  refine ⟨i*z.imI+j*z.imJ+l*z.imK,?_⟩
  linear_combination -k*h+i*e1+j*e2+l*e3
end q23
namespace q83
open Quaternion
abbrev Q:=Quaternion ℤ
def mkQ (r x y z : ℤ):Q:=⟨r,x,y,z⟩
lemma q57 (a b c d A B C D : ℤ) :
    mkQ a b c d*mkQ A B C D =
    mkQ (a*A-b*B-c*C-d*D) (a*B+b*A+c*D-d*C)
        (a*C-b*D+c*A+d*B) (a*D+b*C-c*B+d*A) :=
  Quaternion.ext _ _ (Quaternion.re_mul _ _) (Quaternion.imI_mul _ _)
    (Quaternion.imJ_mul _ _) (Quaternion.imK_mul _ _)
lemma q160 (r x y z : ℤ):normSq (mkQ r x y z)=r^2+x^2+y^2+z^2 :=
  Quaternion.normSq_def' _
def oriented (d : ℕ×ℕ×ℕ) (side:Bool):Q :=
  if side then mkQ 0 d.2.1 (-(d.1:ℤ)) d.2.2 else mkQ 0 d.1 d.2.1 d.2.2
lemma representative (v:Q) (hz:v.re=0) :
    ∃ (d : ℕ×ℕ×ℕ) (side:Bool) (u:Q),normSq u=1∧v*u=u*oriented d side ∧
      ((d.1^2+d.2.1^2+d.2.2^2:ℕ):ℤ)=normSq v:=by
  obtain ⟨r,x,y,z⟩ := v; change r=0 at hz; subst r
  change ∃ d side u,normSq u=1∧mkQ 0 x y z*u=u*oriented d side∧_ =normSq (mkQ 0 x y z)
  have stage:∃ (u:Q) (x' y' z' : ℤ),normSq u=1∧0≤x'∧0≤z' ∧
      mkQ 0 x y z*u=u*mkQ 0 x' y' z'∧x'^2+y'^2+z'^2=x^2+y^2+z^2:=by
    by_cases hx:0≤x<;>by_cases hz:0≤z
    · exact ⟨1,x,y,z,by simp,hx,hz,by simp,rfl⟩
    · refine ⟨mkQ 0 1 0 0,x,-y,-z,by decide,hx,by omega,?_,by ring⟩
      rw [q57,q57]; congr 1<;>ring
    · refine ⟨mkQ 0 0 0 1,-x,-y,z,by decide,by omega,hz,?_,by ring⟩
      rw [q57,q57]; congr 1<;>ring
    · refine ⟨mkQ 0 0 1 0,-x,y,-z,by decide,by omega,by omega,?_,by ring⟩
      rw [q57,q57]; congr 1<;>ring
  obtain ⟨u,X,Y,Z,hu,hX,hZ,e,f⟩ := stage
  by_cases hY:0≤Y
  · refine ⟨(X.toNat,Y.toNat,Z.toNat),false,u,hu,?_,?_⟩
    · simpa [oriented,Int.toNat_of_nonneg,hX,hY,hZ] using e
    · push_cast
      rw [q160]; simpa [hX,hY,hZ] using f
  · have hn:0 ≤ -Y:=by omega
    refine ⟨((-Y).toNat,X.toNat,Z.toNat),true,u,hu,?_,?_⟩
    · simpa [oriented,Int.toNat_of_nonneg,hX,hn,hZ,max_eq_left hn] using e
    · push_cast
      rw [q160]
      simp [hX,max_eq_left hn,hZ]
      linarith only [f]
lemma turn (d : ℕ×ℕ×ℕ) (a b:Bool):∃ h:Q,(normSq h=1∨normSq h=2) ∧
    oriented d a*h=h*oriented d b:=by
  cases a<;>cases b
  · exact ⟨1,Or.inl (by simp),by simp⟩
  · refine ⟨mkQ 1 0 0 1,Or.inr (by decide),?_⟩
    simp only [oriented,Bool.false_eq_true,if_false,if_true,q57]; congr 1<;>ring
  · refine ⟨mkQ 1 0 0 (-1),Or.inr (by decide),?_⟩
    simp only [oriented,Bool.false_eq_true,if_false,if_true,q57]; congr 1<;>ring
  · exact ⟨1,Or.inl (by simp),by simp⟩
end q83
namespace q23
open Quaternion Finset q26 q83
abbrev Triple := ℕ×ℕ×ℕ
def form (s : ℕ) (f:Triple):Prop :=
  0< f.1∧f.2.1≤ f.1∧f.1≤ f.2.2∧4*f.1*f.2.2=s+f.2.1^2
lemma q161 {s : ℕ} {f:Triple} (hs:s%8=3) (hf:form s f) :
    f.1%2=1∧0< f.2.1∧3*f.1^2≤ s:=by
  obtain ⟨ap,ba,ac,eq⟩ := hf
  have tab:∀ a b c:Fin 8,(4*a.val*c.val)%8=(3+b.val^2)%8 →
      a.val%2=1∧b.val%2=1:=by decide
  have congr8:(4*(f.1%8)*(f.2.2%8))%8=(3+(f.2.1%8)^2)%8:=by
    have a:=Nat.mod_modEq f.1 8
    have b:=Nat.mod_modEq f.2.1 8
    have c:=Nat.mod_modEq f.2.2 8
    calc
      _ =(4*f.1*f.2.2)%8:=((Nat.ModEq.refl 4).mul a).mul c
      _ =(s+f.2.1^2)%8:=by rw [eq]
      _ =_ :=(show s ≡ 3 [MOD 8] from hs).add (b.pow 2).symm
  obtain ⟨a,b⟩ := tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ congr8
  dsimp only at a b
  exact ⟨by omega,by omega,by nlinarith only [eq,Nat.pow_le_pow_left ba 2,Nat.mul_le_mul_left f.1 ac]⟩
structure Witness (v:q23.Q) (f t:Triple) where
  q:q23.Q
  d:q23.Q
  side:Bool
  norm:normSq q=f.1
  divides:(Quaternion.coe (f.2.1:ℤ):q23.Q)+v=q*d
  intertwine:v*q=q*oriented t side
lemma q407 {s : ℕ} {v:q23.Q} (v0:v.re=0) (vn:normSq v=s)
    (hs:s%8=3) (f:Triple) (hf:form s f) :
    ∃ t:Triple,t.1^2+t.2.1^2+t.2.2^2=s∧Nonempty (Witness v f t):=by
  obtain ⟨odd,_,_⟩ := q161 hs hf
  let b : ℤ := f.2.1
  let w:=(Quaternion.coe b:q23.Q)+v
  have ww:normSq w=b^2+s:=by
    simp [w,normSq_def',v0] at vn ⊢
    linarith only [vn]
  have eq:(4:ℤ)*f.1*f.2.2=(s:ℤ)+b^2:=by dsimp only [b]; exact_mod_cast hf.2.2.2
  obtain ⟨q,d,hq,hd⟩ := odd_divisor f.1 hf.1 odd w ⟨4*f.2.2,by rw [ww]; linarith only [eq]⟩
  let y:=d*q-(Quaternion.coe b:q23.Q)
  have it:v*q=q*y:=by
    have e:v=q*d-(Quaternion.coe b:q23.Q):=by change (Quaternion.coe b:q23.Q)+v=q*d at hd; rw [←hd]; abel
    dsimp only [y]
    rw [e,sub_mul,mul_sub,mul_assoc,coe_mul_eq_smul,mul_coe_eq_smul]
  have y0:y.re=0:=by
    have e:=congrArg QuaternionAlgebra.re hd
    change b+v.re=(q*d).re at e
    change (d*q).re-b=0
    rw [Quaternion.re_mul] at e ⊢
    rw [v0] at e
    linarith only [e]
  have yn:normSq y=s:=by
    have e:=congrArg normSq it
    simp only [map_mul,hq,vn] at e
    have ap:(0:ℤ)< f.1:=by exact_mod_cast hf.1
    rw [mul_comm (s:ℤ)] at e
    exact (mul_left_cancel₀ ap.ne' e).symm
  obtain ⟨t,side,u,un,ue,te⟩ := representative y y0
  have prod:u*star u=1:=by rw [self_mul_star,un]; rfl
  refine ⟨t,by exact_mod_cast te.trans yn,⟨⟨q*u,star u*d,side,by simp [hq,un],?_,?_⟩⟩⟩
  · change w=_
    rw [hd,mul_assoc,←mul_assoc u,prod,one_mul]
  · rw [←mul_assoc,it,mul_assoc,ue,mul_assoc]
lemma q414 {v q d d':q23.Q} {a b c : ℤ} (pv:primitive v)
    (h:normSq q=a) (hb:(Quaternion.coe b:q23.Q)+v=q*d) (hc:(Quaternion.coe c:q23.Q)+v=q*d'):a∣b-c:=by
  have diff:(Quaternion.coe (b-c):q23.Q)=q*(d-d'):=by rw [mul_sub,←hb,←hc,Quaternion.coe_sub]; abel
  have e:=congrArg (fun w:q23.Q=>star q*w) diff
  change star q*(Quaternion.coe (b-c):q23.Q)=star q*(q*(d-d')) at e
  rw [mul_coe_eq_smul,←mul_assoc,star_mul_self,h,coe_mul_eq_smul] at e
  have e':=congrArg star e
  simp only [Quaternion.star_smul,star_star] at e'
  exact q159 pv hb e'
lemma q415 {s : ℕ} {v:q23.Q} {f g t:Triple}
    (sf:s%8=3) (pv:primitive v) (v0:v.re=0) (vn:normSq v=s)
    (ff:form s f) (gf:form s g) (F:Witness v f t) (G:Witness v g t):f=g:=by
  obtain ⟨od,bp,fb⟩ := q161 sf ff
  obtain ⟨od',bp',gb⟩ := q161 sf gf
  have apos:=ff.1
  have gpos:=gf.1
  obtain ⟨h,nh,turn⟩ := q83.turn t F.side G.side
  let Y:=oriented t G.side
  have y0:Y.re=0:=by dsimp only [Y,oriented]; split<;>rfl
  have gs:=congrArg star G.intertwine
  change star (v*G.q)=star (G.q*Y) at gs
  rw [star_mul,star_mul,Quaternion.star_eq_neg.mpr v0,Quaternion.star_eq_neg.mpr y0,mul_neg,neg_mul,neg_inj] at gs
  let w:=F.q*h*star G.q
  have comm:w*v=v*w:=by
    calc w*v=F.q*(h*(star G.q*v)):=by simp [w,mul_assoc]
         _ =F.q*(h*(Y*star G.q)):=by rw [gs]
         _ =(F.q*(oriented t F.side*h))*star G.q:=by rw [←mul_assoc h,←turn]; simp [mul_assoc]
         _ =v*w:=by simp only [w,←mul_assoc,F.intertwine]
  have wn:normSq w=(f.1:ℤ)*normSq h*g.1:=by simp [w,F.norm,G.norm]
  have bound:2*f.1*g.1< s:=by
    have sqp:0< (f.1:ℤ)^2:=by positivity
    zify at fb gb ⊢
    nlinarith only [fb,gb,sq_nonneg ((f.1:ℤ)-(g.1:ℤ)),sqp]
  have lt:normSq w< normSq v:=by
    rw [vn,wn]
    have bb:(2:ℤ)*f.1*g.1< s:=by exact_mod_cast bound
    rcases nh with e|e<;>rw [e]<;>nlinarith [mul_nonneg (Int.natCast_nonneg f.1) (Int.natCast_nonneg g.1)]
  let r:=w.re
  have wr:w=(Quaternion.coe r:q23.Q):=q398 pv v0 comm lt
  have rn:r^2=(f.1:ℤ)*normSq h*g.1:=by rw [←wn,wr,normSq_coe]
  have one:normSq h=1:=by
    rcases nh with z|z
    · exact z
    · rw [z] at rn
      have E:((r%4)^2)%4=2:=by
        have modpow:((r%4)^2)%4=r^2%4:=(Int.mod_modEq r 4).pow 2
        rw [modpow,rn]
        have fodd:(f.1:ℤ)%2=1:=by exact_mod_cast od
        have godd:(g.1:ℤ)%2=1:=by exact_mod_cast od'
        obtain ⟨i,ei⟩ : ∃ i:ℤ,(f.1:ℤ)=2*i+1:=⟨f.1/2,by omega⟩
        obtain ⟨j,ej⟩ : ∃ j:ℤ,(g.1:ℤ)=2*j+1:=⟨g.1/2,by omega⟩
        rw [ei,ej,show (2*i+1)*2*(2*j+1)=4*(2*i*j+i+j)+2 by ring]
        omega
      have hh:=Int.emod_nonneg r (by decide:(4:ℤ)≠0)
      have hh':=Int.emod_lt_of_pos r (by decide:(0:ℤ)< 4)
      interval_cases r%4<;>norm_num at E
  have rel:r • G.q=(g.1:ℤ) • (F.q*h):=by
    rw [←coe_mul_eq_smul,←wr]
    change (F.q*h*star G.q)*G.q=_
    rw [mul_assoc,star_mul_self,G.norm,mul_coe_eq_smul]
  have divg:=q159 pv G.divides rel
  have rel2:r • F.q=(f.1:ℤ) • (G.q*star h):=by
    have bar:=congrArg star wr
    change star ((F.q*h)*star G.q)=star (Quaternion.coe r:q23.Q) at bar
    simp only [star_mul,star_star,Quaternion.star_coe] at bar
    rw [←coe_mul_eq_smul,←bar]
    simp only [mul_assoc,star_mul_self,F.norm,mul_coe_eq_smul,Algebra.mul_smul_comm]
  have divf:=q159 pv F.divides rel2
  rw [one,mul_one] at rn
  have rn':r.natAbs^2=f.1*g.1:=by
    zify; rw [sq_abs]; exact rn
  have rp:0< r.natAbs:=by
    by_contra! hz
    have e:r.natAbs=0:=by omega
    simp [e,apos.ne',gpos.ne'] at rn'
  have d1:f.1∣r.natAbs:=by simpa using Int.natAbs_dvd_natAbs.mpr divf
  have d2:g.1∣r.natAbs:=by simpa using Int.natAbs_dvd_natAbs.mpr divg
  have p1:=Nat.le_of_dvd rp d1
  have p2:=Nat.le_of_dvd rp d2
  have ee:r.natAbs=f.1∧r.natAbs=g.1:=by
    constructor
    · by_contra ne
      have l:=(Nat.mul_le_mul_left f.1 p2).trans_lt (Nat.mul_lt_mul_of_pos_right (show f.1< r.natAbs by omega) rp)
      nlinarith only [rn',l]
    · by_contra ne
      have l:=(Nat.mul_le_mul_right g.1 p1).trans_lt (Nat.mul_lt_mul_of_pos_left (show g.1< r.natAbs by omega) rp)
      nlinarith only [rn',l]
  have ag:f.1=g.1:=ee.1.symm.trans ee.2
  have sign:r=(g.1:ℤ)∨r= -(g.1:ℤ):=Int.natAbs_eq_natAbs_iff.mp (by simpa using ee.2)
  have left:∃ d',(Quaternion.coe (g.2.1:ℤ):q23.Q)+v=F.q*d':=by
    have ng:(g.1:ℤ)≠0:=by exact_mod_cast gpos.ne'
    rcases sign with e|e
    · rw [e] at rel
      have u:=q70 (g.1:ℤ) ng rel
      exact ⟨h*G.d,by rw [G.divides,u,mul_assoc]⟩
    · rw [e,neg_smul,←smul_neg] at rel
      have u:=q70 (g.1:ℤ) ng rel
      exact ⟨-(h*G.d),by rw [G.divides,←neg_neg G.q,u,neg_mul,mul_neg,mul_assoc]⟩
  obtain ⟨d',hd'⟩ := left
  have dv:=q414 pv F.norm F.divides hd'
  have b1:=ff.2.1
  have b2:=gf.2.1
  have b:f.2.1=g.2.1:=by
    obtain ⟨k,hk⟩ := dv
    have abs1 : |(f.2.1:ℤ)-g.2.1| < (f.1:ℤ):=by rw [abs_lt]; omega
    rw [hk,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at abs1
    have hk0:k=0:=by
      by_contra hn
      have h1:1 ≤ |k| := by have:=abs_pos.mpr hn; omega
      nlinarith only [abs1,mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg f.1)]
    simp [hk0] at hk
    omega
  have e1:=ff.2.2.2
  have e2:=gf.2.2.2
  rw [←ag,←b] at e2
  exact Prod.ext ag (Prod.ext b (Nat.eq_of_mul_eq_mul_left (by positivity:0< 4*f.1) (e1.trans e2.symm)))
end q23
namespace Bridge
open Finset Quaternion q23
theorem result:OMA.q48.H2:=by
  classical
  intro s sp sf sm
  have rep:∃ a b c : ℕ,a^2+b^2+c^2=s:=by
    obtain ⟨x,y,z,h⟩ := ThreeSquares.q358 (s : ℤ) (by positivity) (by omega) (by omega)
    refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
    have hZ:((x.natAbs^2+y.natAbs^2+z.natAbs^2 : ℕ) : ℤ)=s:=by
      push_cast; rw [← h,sq_abs,sq_abs,sq_abs]
    exact_mod_cast hZ
  obtain ⟨a,b,c,r⟩ := rep
  let v:=q83.mkQ 0 a b c
  have v0:v.re=0:=rfl
  have vn:normSq v=s:=by
    rw [q83.q160]
    norm_num
    exact_mod_cast r
  have prim:primitive v:=q392 sf r
  let U:=(range (s+1)) ×ˢ ((range (s+1)) ×ˢ (range (s+1)))
  let F:=U.filter (fun f=>0< f.1∧f.2.1≤ f.1∧f.1≤ f.2.2∧4*f.1*f.2.2=s+f.2.1^2)
  let S:=U.filter (fun u=>u.1^2+u.2.1^2+u.2.2^2=s)
  change F.card≤ S.card
  have image (f) (hf:f∈F):∃ t∈S,Nonempty (Witness v f t):=by
    obtain ⟨t,ht,w⟩ := q407 v0 vn sm f (mem_filter.mp hf).2
    refine ⟨t,mem_filter.mpr ⟨?_,ht⟩,w⟩
    simp only [U,mem_product,mem_range]
    have h (u v w : ℕ) (e:u^2+v^2+w^2=s):u<s+1:=by
      have hu:=Nat.le_self_pow (by decide:2≠0) u
      omega
    exact ⟨h _ _ _ ht,h _ t.1 t.2.2 (by linarith only [ht]),h _ t.1 t.2.1 (by linarith only [ht])⟩
  choose j hj using fun (x:F)=>image x.1 x.2
  let g:F→ S:=fun x=>⟨j x,(hj x).1⟩
  have inj:Function.Injective g:=by
    intro x y h
    have e:j x=j y:=congrArg Subtype.val h
    obtain ⟨wx⟩ := (hj x).2
    obtain ⟨wy⟩ := (hj y).2
    rw [←e] at wy
    exact Subtype.ext (q415 sm prim v0 vn (mem_filter.mp x.2).2 (mem_filter.mp y.2).2 wx wy)
  simpa using Fintype.card_le_of_injective g inj
end Bridge
private theorem q239:OMA.q48.H2:=Bridge.result
end
section
private theorem q428:OMA.q92.H2:=by
  intro h
  have ⟨N,H⟩ := h.exists_forall_of_atTop
  have ⟨S,A,c,s⟩ := H (9*N+5) (by omega)
  have t:∀ x∈S,x%3=0∨x%9=1:=fun x m=>by
    obtain ⟨k,rfl⟩ := A x m
    dsimp only
    have:=k.mul_mod (k+1) 18
    have:=k.mod_lt (by omega:18> 0)
    interval_cases h:k%18<;>omega
  rcases S with ⟨_ | ⟨_,_ | ⟨_,_ | _⟩⟩⟩ <;> simp at * <;> omega
end
section
open Finset Filter
namespace q252
private def ones (M : ℕ) [NeZero M]:=(univ:Finset (ZMod M)).filter (fun z=>z^2=1)
private lemma q439 (M : ℕ) (hM:0< M) (ho:Odd M) [NeZero M] :
    (ones M).card≤ M.divisors.card^2:=by
  let A (z:ZMod M):=M.gcd (z.val+1)
  let B (z:ZMod M):=M.gcd (z.val+(M-1))
  have key (z:ZMod M) (hz:z∈ones M):M∣A z*B z:=by
    apply Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr
    apply (ZMod.natCast_eq_zero_iff _ M).mp
    have ht:((M-1 : ℕ):ZMod M) = -1:=by rw [Nat.cast_sub (by omega),ZMod.natCast_self]; simp
    simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,ht]
    have h:=(mem_filter.mp hz).2
    linear_combination h
  have cop (z:ZMod M):(A z).Coprime (B z):=by
    let g:=(A z).gcd (B z)
    have ga:g∣A z:=Nat.gcd_dvd_left _ _
    have gb:g∣B z:=Nat.gcd_dvd_right _ _
    have gm:g∣M:=ga.trans (Nat.gcd_dvd_left _ _)
    have gp:g∣z.val+1:=ga.trans (Nat.gcd_dvd_right _ _)
    have gn:g∣z.val+(M-1):=gb.trans (Nat.gcd_dvd_right _ _)
    have two:g∣2:=by
      have h:=Nat.dvd_sub (dvd_add gp gm) gn
      rwa [show z.val+1+M-(z.val+(M-1))=2 by omega] at h
    have h:=Nat.dvd_gcd gm two
    change g=1
    rw [show M.gcd 2=1 from Nat.coprime_two_right.mpr ho] at h
    exact Nat.eq_one_of_dvd_one h
  have hi:(ones M).card≤ (M.divisors ×ˢ M.divisors).card:=by
    apply Finset.card_le_card_of_injOn (fun z=>(A z,B z))
    · intro z _
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hM.ne'⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hM.ne'⟩⟩
    · intro z hz w hw e
      have ea:A z=A w:=congrArg Prod.fst e
      have eb:B z=B w:=congrArg Prod.snd e
      have aux (k c : ℕ) (hz':k∣z.val+c) (hw':k∣w.val+c):z.val ≡ w.val [MOD k] :=
        (Nat.ModEq.refl c).add_right_cancel
          ((Nat.modEq_zero_iff_dvd.mpr hz').trans (Nat.modEq_zero_iff_dvd.mpr hw').symm)
      have ha:=aux (A z) 1 (Nat.gcd_dvd_right _ _) (ea ▸ Nat.gcd_dvd_right _ _)
      have hb:=aux (B z) (M-1) (Nat.gcd_dvd_right _ _) (eb ▸ Nat.gcd_dvd_right _ _)
      have hm:=Nat.ModEq.of_dvd (key z hz) ((Nat.modEq_and_modEq_iff_modEq_mul (cop z)).mp ⟨ha,hb⟩)
      exact ZMod.val_injective M (hm.eq_of_lt_of_lt z.val_lt w.val_lt)
  simpa [pow_two] using hi
private def reps (M : ℕ):=(((range (M+1)) ×ˢ (range (M+1))).filter
  (fun v : ℕ × ℕ => v.1^2+2*v.2^2=M))
private def prim (M : ℕ):=(reps M).filter fun v=>v.1.Coprime v.2
private lemma q88 {M : ℕ} {p : ℕ × ℕ} (hp:p∈reps M) :
    p.1^2+2*p.2^2=M:=(mem_filter.mp hp).2
private lemma q262 {M : ℕ} {p : ℕ × ℕ} (hp:p∈prim M):p.2.Coprime M:=by
  obtain ⟨hr,hc⟩ := mem_filter.mp hp
  rw [← q88 hr,show 2*p.2^2=(2*p.2)*p.2 by ring,Nat.coprime_add_mul_right_right]
  exact hc.symm.pow_right 2
private def slope (M : ℕ) (p : ℕ × ℕ):ZMod M:=p.1*(p.2:ZMod M)⁻¹
private lemma q153 {M : ℕ} {p : ℕ × ℕ} (hp:p∈prim M) :
    slope M p*p.2=p.1:=by
  have h:=ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (q262 hp))
  dsimp [slope]
  rw [mul_assoc,mul_comm _ (p.2:ZMod M),h,mul_one]
private lemma q162 {M : ℕ} {p : ℕ × ℕ} (hp:p∈prim M) :
    (slope M p)^2 = -2:=by
  have hu:=(ZMod.isUnit_iff_coprime _ _).mpr (q262 hp)
  apply (hu.pow 2).mul_left_inj.mp
  have h:=congrArg (fun n : ℕ => (n:ZMod M)) (q88 (mem_filter.mp hp).1)
  push_cast at h
  rw [ZMod.natCast_self] at h
  rw [← mul_pow,q153 hp]
  linear_combination h
private lemma q440 (M : ℕ) (hM:0< M):Set.InjOn (slope M) (prim M):=by
  intro p hp q hq e
  have fp:=q88 (mem_filter.mp hp).1
  have fq:=q88 (mem_filter.mp hq).1
  have bound {a b c d : ℕ} (ha:a^2+2*b^2=M) (hc:c^2+2*d^2=M):a*d< M:=by
    have hds:d^2< M:=by nlinarith only [hc,hM,Nat.zero_le (c^2),Nat.zero_le (d^2)]
    nlinarith only [ha,hds,Nat.zero_le (b^2),sq_nonneg ((a:ℤ)-d)]
  have hm:(p.1*q.2 : ℕ) ≡ q.1*p.2 [MOD M]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    rw [← q153 hp,← q153 hq,e]
    ring
  have he:=hm.eq_of_lt_of_lt (bound fp fq) (bound fq fp)
  have hh:M*q.2^2=M*p.2^2:=by
    calc
      M*q.2^2=(p.1*q.2)^2+2*p.2^2*q.2^2:=by rw [← fp]; ring
      _ =(q.1*p.2)^2+2*p.2^2*q.2^2:=by rw [he]
      _ =M*p.2^2:=by rw [← fq]; ring
  have h2:=Nat.eq_of_mul_eq_mul_left hM hh
  apply Prod.ext<;>nlinarith only [h2,fp,fq]
private lemma q429 (M : ℕ) (hM:0< M) (ho:Odd M) :
    (prim M).card≤ M.divisors.card^2:=by
  let:NeZero M:=⟨hM.ne'⟩
  by_cases hn:(prim M).Nonempty
  · obtain ⟨p,hp⟩ := hn
    have htwo:IsUnit (2:ZMod M):=by
      simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr ho)
    have hr:IsUnit (slope M p):=by
      have h:IsUnit ((slope M p)^2):=(q162 hp).symm ▸ htwo.neg
      simpa using h
    obtain ⟨u,hu⟩ := hr
    refine (Finset.card_le_card_of_injOn (t:=ones M) (fun q=>slope M q*(↑(u⁻¹):ZMod M)) ?_ ?_).trans (q439 M hM ho)
    · intro q hq
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [mul_pow,q162 hq,← q162 hp,← hu,← mul_pow]
      simp
    · intro q hq r hr eq
      exact q440 M hM hq hr ((u⁻¹).isUnit.mul_left_inj.mp eq)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
private def common (p : ℕ × ℕ):=p.1.gcd p.2
private def normalize (g : ℕ) (p : ℕ × ℕ):=(p.1/g,p.2/g)
private lemma rescale (p : ℕ × ℕ):common p*(normalize (common p) p).1=p.1 ∧
    common p*(normalize (common p) p).2=p.2:=by
  constructor<;>rw [mul_comm]
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
private lemma q240 {N : ℕ} {p : ℕ × ℕ} (hp:p∈reps N) :
    (common p)^2*((normalize (common p) p).1^2+2*(normalize (common p) p).2^2)=N:=by
  calc
    _ =(common p*(normalize (common p) p).1)^2 +
        2*(common p*(normalize (common p) p).2)^2:=by ring
    _ =_ :=by rw [(rescale p).1,(rescale p).2,q88 hp]
private lemma q441 (N : ℕ) (hn:0< N) (ho:Odd N) :
    (reps N).card≤ N.divisors.card^3:=by
  have inDiv {p : ℕ × ℕ} (hp:p∈reps N):common p∈N.divisors:=by
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hn.ne'⟩
    have h:=q240 hp
    rw [← h]
    exact (dvd_pow_self _ (by decide:2≠0)).trans (dvd_mul_right _ _)
  suffices hs:(reps N).card≤ N.divisors.card^2*N.divisors.card by
    simpa [pow_succ] using hs
  apply Finset.card_le_mul_card_image_of_maps_to (f:=common) (fun p hp=>inDiv hp)
  intro g hg
  have gpos:=Nat.pos_of_mem_divisors hg
  let S:=(reps N).filter (fun p=>common p=g)
  change S.card≤ _
  by_cases hne:S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨p,hp⟩ := hne
  have factor {v : ℕ × ℕ} (hv:v∈S) :
      g^2*((normalize g v).1^2+2*(normalize g v).2^2)=N:=by
    obtain ⟨hr,hg⟩ := mem_filter.mp hv
    simpa only [← hg] using q240 hr
  let M:=(normalize g p).1^2+2*(normalize g p).2^2
  have gp:g^2*M=N:=factor hp
  have hM:0< M:=by
    by_contra! h
    have hz:M=0:=by omega
    rw [hz,mul_zero] at gp
    omega
  have hdiv:M∣N:=gp ▸ dvd_mul_left _ _
  have oddM:Odd M:=(Nat.odd_mul.mp (gp.symm ▸ ho)).2
  have normed {v : ℕ × ℕ} (hv:v∈S):normalize g v∈prim M:=by
    have eq:=Nat.eq_of_mul_eq_mul_left (pow_pos gpos 2) ((factor hv).trans gp.symm)
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,eq⟩,?_⟩
    · nlinarith only [eq,Nat.le_mul_self (normalize g v).1,Nat.zero_le ((normalize g v).2^2)]
    · nlinarith only [eq,Nat.le_mul_self (normalize g v).2,Nat.zero_le ((normalize g v).1^2)]
    · have e:=(mem_filter.mp hv).2
      change (v.1/g).Coprime (v.2/g)
      rw [← e]
      exact Nat.coprime_div_gcd_div_gcd (show 0< common v by rw [e]; exact gpos)
  have inj:Set.InjOn (normalize g) S:=by
    intro v hv w hw e
    have ev:=(mem_filter.mp hv).2
    have ew:=(mem_filter.mp hw).2
    have rv:=rescale v
    have rw':=rescale w
    rw [ev] at rv
    rw [ew] at rw'
    rw [e] at rv
    exact Prod.ext (rv.1.symm.trans rw'.1) (rv.2.symm.trans rw'.2)
  exact (Finset.card_le_card_of_injOn (normalize g) (fun _ hv=>normed hv) inj).trans
    ((q429 M hM oddM).trans (Nat.pow_le_pow_left (Finset.card_le_card
      (Nat.divisors_subset_of_dvd hn.ne' hdiv)) 2))
private theorem succ_le_geometric (r : ℝ) (hr:1< r) (a : ℕ) :
    (a : ℝ)+1≤ (1+(r-1)⁻¹)*r^a:=by
  have h₁:=a.cast_le_pow_div_sub hr
  have h₂:(1 : ℝ)≤ r^a:=one_le_pow₀ hr.le
  calc
    (a : ℝ)+1≤ r^a/(r-1)+r^a:=add_le_add h₁ h₂
    _ =(1+(r-1)⁻¹)*r^a:=by ring
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ,0< C∧∀ n : ℕ,(n.divisors.card : ℝ)≤ C*(n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr:1< r:=Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1+(r-1)⁻¹
  have hc:1≤ c:=by
    have hh:0≤ (r-1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0:0< c:=lt_of_lt_of_le zero_lt_one hc
  have ht:Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c^N,pow_pos hc0 _,?_⟩
  intro n
  by_cases hn:n=0
  · simp [hn,Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp:p∈n.primeFactors) :
      (n.factorization p : ℝ)+1 ≤
        (if p< N then c else 1)*((p : ℝ) ^ ε)^n.factorization p:=by
    have hp2:(2 : ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall:p< N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall,one_mul]
      have hh:(n.factorization p : ℝ)+1≤ (2 : ℝ)^n.factorization p:=by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant:(∏ p∈n.primeFactors,if p< N then c else 1)≤ c^N:=by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one,mul_one,Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p=>p< N) ⊆
      Finset.range N from fun p hp=>Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers:(∏ p∈n.primeFactors,((p : ℝ) ^ ε)^n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε,Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ =>by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p∈n.primeFactors,((n.factorization p : ℝ)+1):=by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p∈n.primeFactors,
        (if p< N then c else 1)*((p : ℝ) ^ ε)^n.factorization p :=
      Finset.prod_le_prod (fun p _ =>by positivity) hfactor
    _ =(∏ p∈n.primeFactors,if p< N then c else 1)*(n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib,hpowers]
    _ ≤ c^N*(n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)
theorem q452:∀ᶠ m : ℕ in atTop,let N:=8*m+3
    (((range (N+1)) ×ˢ (range (N+1))).filter
      (fun p : ℕ × ℕ => p.1^2+2*p.2^2=N)).card≤ N.sqrt.sqrt:=by
  obtain ⟨C,hC,hdiv⟩ := divisors_card_le_rpow (1/24) (by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C^24))] with m hm
  let N:=8*m+3
  have oddN:Odd N:=⟨4*m+1,by dsimp [N]; omega⟩
  have pos:0< N:=by dsimp [N]; omega
  have large:C^24≤ (N:ℝ):=hm.trans (by exact_mod_cast (show m≤ N by dsimp [N]; omega))
  have bound:(N.divisors.card : ℝ)^24≤ (N:ℝ)^2:=by
    calc
      _ ≤ (C*(N:ℝ)^(1/24:ℝ))^24:=pow_le_pow_left₀ (by positivity) (hdiv N) 24
      _ =C^24*N:=by rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]; norm_num
      _ ≤ (N:ℝ)^2:=by rw [sq]; exact mul_le_mul_of_nonneg_right large (by positivity)
  have hsq:(N.divisors.card^12)^2≤ N^2:=by
    rw [← pow_mul]
    exact_mod_cast bound
  have ht:N.divisors.card^12≤ N:=by nlinarith only [hsq]
  apply (q441 N pos oddN).trans
  rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul,← pow_mul]
  exact ht
end q252
private theorem q241:OMA.q64.H2:=q252.q452
end
section
private theorem q242:OMA.q63.H2:=by
  unfold OMA.q63.H2
  rw [Filter.eventually_atTop]
  refine ⟨3^20,fun m hm => ?_⟩
  dsimp only
  set N:=8*m+3
  have hN_gt:(3 : ℝ)^20< (N : ℝ):=by
    have:3^20< N:=by omega
    exact_mod_cast this
  have hN_pos:(0 : ℝ)< (N : ℝ):=lt_trans (by positivity) hN_gt
  have hsqrt4:(N.sqrt.sqrt : ℝ)^4≤ (N : ℝ):=by
    have h1:N.sqrt.sqrt*N.sqrt.sqrt≤ N.sqrt:=Nat.sqrt_le N.sqrt
    have h2:N.sqrt*N.sqrt≤ N:=Nat.sqrt_le N
    have h3:N.sqrt.sqrt^4≤ N:=by
      calc N.sqrt.sqrt^4=(N.sqrt.sqrt*N.sqrt.sqrt)*(N.sqrt.sqrt*N.sqrt.sqrt):=by ring
        _ ≤ N.sqrt*N.sqrt:=Nat.mul_le_mul h1 h1
        _ ≤ N:=h2
    exact_mod_cast h3
  have hpow:(3*(N.sqrt.sqrt : ℝ))^20< ((N : ℝ)^(3/10 : ℝ))^20:=by
    have hR:((N : ℝ)^(3/10 : ℝ))^20=(N : ℝ)^6:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul (le_of_lt hN_pos)]
      norm_num
    rw [hR]
    calc (3*(N.sqrt.sqrt : ℝ))^20
        = (3 : ℝ)^20*((N.sqrt.sqrt : ℝ)^4)^5:=by ring
      _ ≤ (3 : ℝ)^20*(N : ℝ)^5:=by
          gcongr
      _ < (N : ℝ)*(N : ℝ)^5:=by
          gcongr
      _ =(N : ℝ)^6:=by ring
  by_contra! hle
  have hpow_le:((N : ℝ)^(3/10 : ℝ))^20≤ (3*(N.sqrt.sqrt : ℝ))^20 :=
    pow_le_pow_left₀ (by positivity) hle 20
  linarith
end
section
noncomputable section
open scoped ArithmeticFunction.vonMangoldt
open Complex NumberField
namespace q14
structure q9 where
  N : ℕ
  [ne:NeZero N]
  χ : DirichletCharacter ℂ N
  prim : χ.IsPrimitive
instance (ψ : q9):NeZero ψ.N := ψ.ne
namespace q9
def one:q9:=⟨1,1,DirichletCharacter.isPrimitive_one_level_one⟩
def inv (ψ : q9):q9 :=
  ⟨ψ.N,ψ.χ⁻¹,by
    have h : ψ.χ.conductor = ψ.N := ψ.prim
    exact (DirichletCharacter.conductor_inv ψ.χ).trans h⟩
def of {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N):q9 :=
  @q9.mk χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
def IsReal (ψ : q9):Prop:=∀ a:ZMod ψ.N,(ψ.χ a).im=0
private theorem q317 {N d : ℕ} [NeZero N] [NeZero d]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ d)
    (hd:d∣N) (hc:DirichletCharacter.changeLevel hd ψ = χ)
    (h1 : ψ.IsPrimitive) (h2 : χ.IsPrimitive) (he:d=N) :
    q9.mk d ψ h1=q9.mk N χ h2:=by
  subst he
  rw [DirichletCharacter.changeLevel_self] at hc
  subst hc
  rfl
theorem q46 (ψ : q9):q9.of ψ.χ = ψ := by
  have:NeZero ψ.χ.conductor:=⟨ψ.χ.conductor_ne_zero⟩
  exact q317 ψ.χ ψ.χ.primitiveCharacter ψ.χ.conductor_dvd_level
    ψ.χ.changeLevel_primitiveCharacter ψ.χ.primitiveCharacter_isPrimitive ψ.prim ψ.prim
end q9
end q14
end
noncomputable section
open Complex DirichletCharacter Filter Topology
open scoped ArithmeticFunction.vonMangoldt
namespace q14
theorem q275 {s : ℂ} (hs:1< s.re) :
    LSeries (fun n=>(Λ n : ℂ)) s = -deriv riemannZeta s/riemannZeta s:=by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
theorem q269 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs:1< s.re) :
    LSeries (fun n => χ n*(Λ n : ℂ)) s =
      -deriv (LFunction χ) s/LFunction χ s:=by
  rw [LFunction_eq_LSeries χ hs,deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs
end q14
end
noncomputable section
open Complex DirichletCharacter Finset q14
open scoped ArithmeticFunction.vonMangoldt
namespace q14.q142
theorem q281 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hχs : χ ≠ 1∨s≠1) (hs:1≤ s.re) :
    LFunction χ s≠0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs
theorem q295 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1):LFunction χ 1≠0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero hχ
end q14.q142
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace q14.q7
def q30 (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ,if n=0 then (0 : ℂ) else (a n : ℂ)*(n : ℂ)^(-s)
theorem q81 (a : ℕ → ℝ) (s : ℂ) :
    q30 a s=LSeries (fun n=>(a n : ℂ)) s:=by
  unfold q30 LSeries
  refine tsum_congr fun n => ?_
  by_cases hn:n=0
  · simp [hn,LSeries.term_zero]
  · simp [hn,Complex.cpow_neg,div_eq_mul_inv]
theorem q327 {a : ℕ → ℝ} (ha0:a 0=0) (ha:∀ n,0≤ a n) (s : ℂ) :
    LSeriesSummable (fun n=>(a n : ℂ)) s↔Summable (fun n : ℕ => a n*(n : ℝ)^(-s.re)):=by
  rw [LSeriesSummable,← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn:n=0
  · subst hn
    simp [LSeries.term_zero,ha0]
  · have hpos:(0 : ℝ)< (n : ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),Real.rpow_neg hpos.le,
      div_eq_mul_inv]
private lemma q359 (f : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] f) n=(Complex.log (n : ℂ))^k*f n:=by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ]
    ring
theorem q332 {a : ℕ → ℝ} (ha0:a 0=0) (ha:∀ n,0≤ a n)
    {σ₀ σ : ℝ} (hconv:∀ x : ℝ,σ₀< x→ LSeriesSummable (fun n=>(a n : ℂ)) (x : ℂ))
    (hσ : σ₀ < σ) (k : ℕ) :
    Summable (fun n : ℕ => a n*(Real.log (n : ℝ))^k*(n : ℝ)^(-σ)):=by
  set ε : ℝ := (σ - σ₀)/2 with hε_def
  have hε0:0 < ε := by linarith
  have hσ' : σ₀ < σ - ε := by linarith
  have hbase:Summable (fun n : ℕ => a n*(n : ℝ)^(-(σ - ε))) :=
    (q327 ha0 ha ((σ - ε : ℝ) : ℂ)).mp (hconv (σ - ε) hσ')
  have hC:∃ C : ℝ,0< C∧∀ n : ℕ,1≤ n→ (Real.log (n : ℝ))^k≤ C*(n : ℝ) ^ ε := by
    by_cases hk:k=0
    · subst hk
      refine ⟨1,one_pos,fun n hn => ?_⟩
      have hn1:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr hn
      simp [Real.one_le_rpow hn1 hε0.le]
    · have hkpos:(0 : ℝ)< (k : ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      set α : ℝ := ε / (k : ℝ) with hα_def
      have hα0:0 < α := div_pos hε0 hkpos
      refine ⟨(1 / α)^k,by positivity,fun n hn => ?_⟩
      have hn1:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr hn
      have hn0:(0 : ℝ)< (n : ℝ):=zero_lt_one.trans_le hn1
      have hlog:Real.log (n : ℝ)≤ (1 / α)*(n : ℝ) ^ α := by
        have h:=Real.log_le_rpow_div hn0.le hα0
        linarith [show (n : ℝ) ^ α / α = (1 / α)*(n : ℝ) ^ α by ring]
      calc (Real.log (n : ℝ))^k
          ≤ ((1 / α)*(n : ℝ) ^ α)^k :=
            pow_le_pow_left₀ (Real.log_nonneg hn1) hlog k
        _ =(1 / α)^k*((n : ℝ) ^ α)^k:=mul_pow _ _ k
        _ =(1 / α)^k*(n : ℝ)^(α * (k : ℝ)):=by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α) k,← Real.rpow_mul hn0.le]
        _ =(1 / α)^k*(n : ℝ) ^ ε := by
            rw [hα_def,div_mul_cancel₀ _ hkpos.ne']
  obtain ⟨C,hC0,hCbd⟩ := hC
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hbase.mul_left C)
  · by_cases hn:n=0
    · subst hn; simp [ha0]
    · have hn1:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      exact mul_nonneg (mul_nonneg (ha n) (pow_nonneg (Real.log_nonneg hn1) k))
        (Real.rpow_nonneg (zero_le_one.trans hn1) (-σ))
  · by_cases hn:n=0
    · subst hn; simp [ha0]
    · have hn1:1≤ n:=Nat.pos_of_ne_zero hn
      have hn0:(0 : ℝ)< (n : ℝ):=Nat.cast_pos.mpr hn1
      have h1:=hCbd n hn1
      have hpow:(n : ℝ) ^ ε * (n : ℝ)^(-σ)=(n : ℝ)^(-(σ - ε)):=by
        rw [← Real.rpow_add hn0]
        congr 1; ring
      calc a n*(Real.log (n : ℝ))^k*(n : ℝ)^(-σ)
          ≤ a n*(C*(n : ℝ) ^ ε)*(n : ℝ)^(-σ):=by
            gcongr
            exact ha n
        _ =C*(a n*((n : ℝ) ^ ε * (n : ℝ)^(-σ))):=by ring
        _ =C*(a n*(n : ℝ)^(-(σ - ε))):=by rw [hpow]
theorem q277 {a : ℕ → ℝ} (ha0:a 0=0)
    {σ₀ σ : ℝ} (hconv:∀ x : ℝ,σ₀< x→ LSeriesSummable (fun n=>(a n : ℂ)) (x : ℂ))
    (hσ : σ₀ < σ) (k : ℕ) :
    (-1 : ℂ)^k*iteratedDeriv k (q30 a) (σ : ℂ) =
      ((∑' n : ℕ,a n*(Real.log (n : ℝ))^k*(n : ℝ)^(-σ) : ℝ) : ℂ):=by
  have hfun:q30 a=LSeries (fun n=>(a n : ℂ)):=funext (q81 a)
  rw [hfun]
  have habs:LSeries.abscissaOfAbsConv (fun n=>(a n : ℂ))≤ (σ₀:EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hconv
  have hlt:LSeries.abscissaOfAbsConv (fun n=>(a n : ℂ))< ((σ : ℂ).re:EReal):=by
    rw [Complex.ofReal_re]
    exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hσ)
  rw [LSeries_iteratedDeriv k hlt,← mul_assoc,← mul_pow]
  have hsign:((-1 : ℂ)*(-1 : ℂ))^k=1:=by norm_num
  rw [hsign,one_mul,LSeries,Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn:n=0
  · subst hn
    simp [LSeries.term_zero,ha0]
  · have hn0:(0 : ℝ)< (n : ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn,q359]
    have hlog:Complex.log (n : ℂ)=(Real.log (n : ℝ) : ℂ):=by
      rw [← Complex.ofReal_natCast,Complex.ofReal_log hn0.le]
    have hcpow:(n : ℂ)^(σ : ℂ)=(((n : ℝ) ^ σ : ℝ) : ℂ):=by
      rw [← Complex.ofReal_natCast,Complex.ofReal_cpow hn0.le]
    rw [hlog,hcpow,Real.rpow_neg hn0.le]
    push_cast
    rw [div_eq_mul_inv]
    ring
def q5 (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Icc 1 ⌊x⌋₊,a n
theorem q132 (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1:(k : ℝ)≤ t)
    (ht2:t< ((k+1 : ℕ) : ℝ)) :
    q5 a t=q5 a (k : ℝ):=by
  unfold q5
  have hfl : ⌊t⌋₊ = k:=(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1,by exact_mod_cast ht2⟩
  rw [hfl,Nat.floor_natCast]
theorem q69 (a : ℕ → ℂ):Measurable (q5 a):=by
  have h:q5 a=(fun k : ℕ => ∑ n∈Finset.Icc 1 k,a n) ∘ Nat.floor:=rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
private lemma q311 (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd:∀ t∈Set.uIcc (k : ℝ) ((k+1 : ℕ) : ℝ),HasDerivAt φ (φ' t) t)
    (hc:ContinuousOn φ' (Set.uIcc (k : ℝ) ((k+1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k+1 : ℕ) : ℝ),q5 a t * φ' t =
      q5 a (k : ℝ)*(φ ((k+1 : ℕ) : ℝ) - φ (k : ℝ)):=by
  have hle:(k : ℝ)≤ ((k+1 : ℕ) : ℝ):=by push_cast; linarith
  have hae:∀ᵐ t ∂volume,t∈Set.uIoc (k : ℝ) ((k+1 : ℕ) : ℝ) →
      q5 a t * φ' t=q5 a (k : ℝ) * φ' t:=by
    have hne:∀ᵐ t ∂volume,t≠((k+1 : ℕ) : ℝ):=by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle,Set.mem_Ioc] at ht
    rw [q132 a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
private lemma q289 (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc:ContinuousOn φ' (Set.uIcc (k : ℝ) ((k+1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t=>q5 a t * φ' t) volume (k : ℝ) ((k+1 : ℕ) : ℝ):=by
  have hle:(k : ℝ)≤ ((k+1 : ℕ) : ℝ):=by push_cast; linarith
  have hconst:IntervalIntegrable (fun t=>q5 a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k+1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne:∀ᵐ t ∂volume,t≠((k+1 : ℕ) : ℝ):=by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle,Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (q132 a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm
theorem q350 (a : ℕ → ℂ) {x : ℝ} (hx:1≤ x) {φ φ' : ℝ → ℂ}
    (hd:∀ t∈Set.Icc (1 : ℝ) x,HasDerivAt φ (φ' t) t)
    (hc:ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n∈Finset.Icc 1 ⌊x⌋₊,a n * φ (n : ℝ) =
      q5 a x * φ x - ∫ t in (1 : ℝ)..x,q5 a t * φ' t:=by
  have hN1:1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le:(⌊x⌋₊ : ℝ)≤ x:=Nat.floor_le (zero_le_one.trans hx)
  have hint_nat:∀ N : ℕ,1≤ N→ (N : ℝ)≤ x →
      IntervalIntegrable (fun t=>q5 a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n∈Finset.Icc 1 N,a n * φ (n : ℝ) =
        q5 a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ),q5 a t * φ' t:=by
    intro N hN
    induction N,hN using Nat.le_induction with
    | base =>
      intro _
      simp [q5]
    | succ m hm ih =>
      intro hm1
      have hm_le:(m : ℝ)≤ x:=le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m,heq_m⟩ := ih hm_le
      have hsub_u:Set.uIcc (m : ℝ) ((m+1 : ℕ) : ℝ)⊆Set.Icc (1 : ℝ) x:=by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R:(1 : ℝ)≤ (m : ℝ):=Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1,le_trans ht.2 hm1⟩
      have hint_step:=q289 a m (hc.mono hsub_u)
      have hval_step:=q311 a m (fun t ht=>hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step,hval_step]
      have hIcc:Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m):=by
        ext k; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
      have hnot:m+1∉Finset.Icc 1 m:=by simp
      have hstep_succ:q5 a ((m+1 : ℕ) : ℝ)=q5 a (m : ℝ)+a (m+1):=by
        unfold q5
        rw [Nat.floor_natCast,Nat.floor_natCast,hIcc,Finset.sum_insert hnot]
        ring
      rw [hIcc,Finset.sum_insert hnot,heq_m,hstep_succ]
      ring
  obtain ⟨hint_N,heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  have hsub_tail:Set.uIcc (⌊x⌋₊ : ℝ) x⊆Set.Icc (1 : ℝ) x:=by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1,ht.2⟩
  have htail_ae:∀ᵐ t ∂volume,t∈Set.uIoc (⌊x⌋₊ : ℝ) x →
      q5 a t * φ' t=q5 a (⌊x⌋₊ : ℝ) * φ' t:=by
    have hne:∀ᵐ t ∂volume,t≠x:=by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le,Set.mem_Ioc] at ht
    have hlt:t< ((⌊x⌋₊ + 1 : ℕ) : ℝ):=lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [q132 a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail:IntervalIntegrable (fun t=>q5 a t * φ' t) volume (⌊x⌋₊ : ℝ) x:=by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (q5 a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x,q5 a t * φ' t =
      q5 a (⌊x⌋₊ : ℝ)*(φ x - φ (⌊x⌋₊ : ℝ)):=by
    rw [intervalIntegral.integral_congr_ae htail_ae,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x:q5 a x=q5 a (⌊x⌋₊ : ℝ):=by
    unfold q5; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail,hval_tail,heq_N,
    hstep_x]
  ring
theorem q186 (a : ℕ → ℂ) {x : ℝ} (hx:1≤ x) (s : ℂ) :
    ∑ n∈Finset.Icc 1 ⌊x⌋₊,a n*(n : ℂ)^(-s) =
      q5 a x*(x : ℂ)^(-s)+s * ∫ t in (1 : ℝ)..x,q5 a t*(t : ℂ)^(-s-1):=by
  have hd:∀ t∈Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ)^(-s)) ((-s)*(t : ℂ)^(-s-1)) t:=by
    intro t ht
    have ht0:(0 : ℝ)< t:=zero_lt_one.trans_le ht.1
    have htC:(t : ℂ)≠0:=by exact_mod_cast ht0.ne'
    have hfun:(fun u : ℝ => (u : ℂ)^(-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ)*(-s)):=by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC:(u : ℂ)≠0:=by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC,Complex.ofReal_log hu.le]
    have h1:HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ)*(-s)))
        (cexp ((Real.log t : ℂ)*(-s))*(((t⁻¹ : ℝ) : ℂ)*(-s))) t:=by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp:cexp ((Real.log t : ℂ)*(-s))=(t : ℂ)^(-s):=by
      rw [Complex.cpow_def_of_ne_zero htC,Complex.ofReal_log ht0.le]
    rw [hcp,Complex.cpow_sub _ _ htC,Complex.cpow_one]
    push_cast; field_simp
  have hc:ContinuousOn (fun t : ℝ => (-s)*(t : ℂ)^(-s-1)) (Set.Icc (1 : ℝ) x):=by
    refine continuousOn_const.mul ?_
    have hcont_exp:ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ)*(-s-1))) (Set.Icc (1 : ℝ) x):=by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht=>(zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0:(0 : ℝ)< t:=zero_lt_one.trans_le ht.1
    have htC:(t : ℂ)≠0:=by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC,← Complex.ofReal_log ht0.le]
  have hab:=q350 a hx hd hc
  have hcast:∀ n∈Finset.Icc 1 ⌊x⌋₊,a n*((n : ℝ) : ℂ)^(-s)=a n*(n : ℂ)^(-s):=by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x,q5 a t*((-s)*(t : ℂ)^(-s-1)) =
      (-s) * ∫ t in (1 : ℝ)..x,q5 a t*(t : ℂ)^(-s-1):=by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ =>by ring
  rw [hint]
  ring
theorem q66 {E : ℝ → ℂ} (hE:Measurable E) {C θ : ℝ}
    (hbd:∀ t : ℝ,1≤ t → ‖E t‖ ≤ C*t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t*(t : ℂ)^(-s-1)) (Ioi (1 : ℝ)):=by
  have hexp : θ - s.re-1 < -1:=by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow:Measurable (fun t : ℝ => (t : ℂ)^(-s-1)) :=
      Complex.measurable_ofReal.pow_const (-s-1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0:(0 : ℝ)< t:=zero_lt_one.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre:(-s-1).re = -s.re-1:=by simp
    rw [hre]
    calc ‖E t‖ * t^(-s.re-1)
        ≤ (C*t ^ θ)*t^(-s.re-1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ =C*(t ^ θ * t^(-s.re-1)):=by ring
      _ =C*t^(θ - s.re-1):=by
          rw [← Real.rpow_add ht0]; congr 2; ring
theorem q95 {E : ℝ → ℂ} (hE:Measurable E) {C θ : ℝ} (hC:0≤ C)
    (hbd:∀ t : ℝ,1≤ t → ‖E t‖ ≤ C*t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ),E t*(t : ℂ)^(-z-1))
      (∫ t in Ioi (1 : ℝ),E t*(-(Real.log t : ℂ)*(t : ℂ)^(-s-1))) s:=by
  set δ : ℝ := (s.re - θ)/2 with hδ_def
  have hδ0:0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0:0< e:=by linarith
  have hre:∀ z∈Metric.ball s δ,θ + δ ≤ z.re:=by
    intro z hz
    rw [Metric.mem_ball,dist_eq_norm] at hz
    have h1:=(abs_le.mp ((Complex.abs_re_le_norm (z-s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF:∀ z : ℂ,AEStronglyMeasurable (fun t : ℝ => E t*(t : ℂ)^(-z-1))
      (volume.restrict (Ioi 1)):=fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z-1))).aestronglyMeasurable
  have hmeasF':AEStronglyMeasurable
      (fun t : ℝ => E t*(-(Real.log t : ℂ)*(t : ℂ)^(-s-1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s-1)))).aestronglyMeasurable
  have hint:=q66 hE hbd hs
  have hdom_int:Integrable (fun t : ℝ => C*e⁻¹ * t^(-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z t=>E t*(t : ℂ)^(-z-1))
    (F':=fun z t=>E t*(-(Real.log t : ℂ)*(t : ℂ)^(-z-1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1:(1 : ℝ)< t:=ht
    have ht0:(0 : ℝ)< t:=zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re:=hre z hz
    have hlog:Real.log t≤ e⁻¹ * t^e:=by
      have:=Real.log_le_rpow_div ht0.le he0
      linarith [show t^e/e=e⁻¹ * t^e by ring]
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z:(-z-1).re = -z.re-1:=by simp
    rw [hre_z]
    have hz_pow:t^(-z.re-1)≤ t^(-(θ + δ)-1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb:t ^ θ * (t^e*t^(-(θ + δ)-1))=t^(-1 - δ / 2):=by
      rw [← Real.rpow_add ht0,← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t*t^(-z.re-1))
        ≤ (C*t ^ θ)*((e⁻¹ * t^e)*t^(-(θ + δ)-1)):=by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ =C*e⁻¹ * (t ^ θ * (t^e*t^(-(θ + δ)-1))):=by ring
      _ =C*e⁻¹ * t^(-1 - δ / 2):=by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0:(0 : ℝ)< t:=zero_lt_one.trans ht
    have htC:(t : ℂ)≠0:=by exact_mod_cast ht0.ne'
    have hfun:(fun w : ℂ => E t*(t : ℂ)^(-w-1)) =
        fun w : ℂ => E t*cexp ((Real.log t : ℂ)*(-w-1)):=by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC,Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1:HasDerivAt (fun w : ℂ => (Real.log t : ℂ)*(-w-1)) (-(Real.log t : ℂ)) z:=by
      have h0:HasDerivAt (fun w : ℂ => -w-1) (-1 : ℂ) z:=by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC,Complex.ofReal_log ht0.le]
    ring
theorem q173 {E : ℝ → ℂ} (hE:Measurable E) {C θ : ℝ} (hC:0≤ C)
    (hbd:∀ t : ℝ,1≤ t → ‖E t‖ ≤ C*t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1+s * ∫ t in Ioi (1 : ℝ),E t*(t : ℂ)^(-s-1))
      {s : ℂ | θ < s.re}:=by
  have hopen:IsOpen {s : ℂ | θ < s.re}:=isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd:=q95 hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt
theorem q120 {a : ℕ → ℂ} {C θ : ℝ}
    (hbd:∀ t : ℝ,1≤ t → ‖q5 a t‖ ≤ C*t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum:LSeriesSummable a s) :
    LSeries a s=s * ∫ t in Ioi (1 : ℝ),q5 a t*(t : ℂ)^(-s-1):=by
  have hLHS:Tendsto (fun N : ℕ => ∑ n∈Finset.Icc 1 N,a n*(n : ℂ)^(-s)) atTop
      (𝓝 (LSeries a s)):=by
    have h1:=hsum.hasSum.tendsto_sum_nat
    have h2:Tendsto (fun N : ℕ => ∑ n∈Finset.range (N+1),LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset:Finset.range (N+1)=insert 0 (Finset.Icc 1 N):=by
      ext n; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega
    rw [hset,Finset.sum_insert (by simp:(0 : ℕ)∉Finset.Icc 1 N),LSeries.term_zero,zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0:n≠0:=Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0,Complex.cpow_neg,div_eq_mul_inv]
  have hBdry:Tendsto (fun N : ℕ => q5 a (N : ℝ)*(N : ℂ)^(-s)) atTop (𝓝 0):=by
    have hpow:Tendsto (fun N : ℕ => C*((N : ℝ)^(-(s.re - θ)))) atTop (𝓝 0):=by
      have h:=((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1:(1 : ℝ)≤ (N : ℝ):=Nat.one_le_cast.mpr hN
    have hN0:(0 : ℝ)< (N : ℝ):=zero_lt_one.trans_le hN1
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos hN,neg_re]
    calc ‖q5 a (N : ℝ)‖ * (N : ℝ)^(-s.re)
        ≤ (C*(N : ℝ) ^ θ)*(N : ℝ)^(-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ =C*((N : ℝ) ^ θ * (N : ℝ)^(-s.re)):=by ring
      _ =C*(N : ℝ)^(-(s.re - θ)):=by
          rw [← Real.rpow_add hN0]; congr 2; ring
  have hint:=q66 (q69 a) hbd hs
  have hInt:Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ),q5 a t*(t : ℂ)^(-s-1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ),q5 a t*(t : ℂ)^(-s-1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS:Tendsto (fun N : ℕ =>
      q5 a (N : ℝ)*(N : ℂ)^(-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ),q5 a t*(t : ℂ)^(-s-1))
      atTop (𝓝 (0+s * ∫ t in Ioi (1 : ℝ),q5 a t*(t : ℂ)^(-s-1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq:(fun N : ℕ => ∑ n∈Finset.Icc 1 N,a n*(n : ℂ)^(-s)) =ᶠ[atTop]
      (fun N : ℕ => q5 a (N : ℝ)*(N : ℂ)^(-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ),q5 a t*(t : ℂ)^(-s-1)):=by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h:=q186 a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS
theorem q300 {a : ℕ → ℂ} {C : ℝ}
    (hbd:∀ t : ℝ,1≤ t → ‖q5 a t‖ ≤ C*t) {s : ℂ} (hs:1< s.re)
    (hsum:LSeriesSummable a s) :
    LSeries a s-1/(s-1) =
      1+s * ∫ t in Ioi (1 : ℝ),(q5 a t-(t : ℂ))*(t : ℂ)^(-s-1):=by
  have hs1:s-1≠0:=fun h=>by
    have:=congrArg Complex.re h; simp at this; linarith
  have ha_pow:(-s).re < -1:=by simp; linarith
  have hlin_int:IntegrableOn (fun t : ℝ => (t : ℂ)*(t : ℂ)^(-s-1)) (Ioi (1 : ℝ)):=by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC:(t : ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC,Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ),(t : ℂ)*(t : ℂ)^(-s-1)=1/(s-1):=by
    have hcongr:EqOn (fun t : ℝ => (t : ℂ)*(t : ℂ)^(-s-1))
        (fun t : ℝ => (t : ℂ)^(-s)) (Ioi (1 : ℝ)):=fun t ht=>by
      have htC:(t : ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC,Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one,Complex.ofReal_one,Complex.one_cpow]
    have h1s : -s+1 = -(s-1):=by ring
    rw [h1s]; field_simp
  have hstep_int:IntegrableOn (fun t : ℝ => q5 a t*(t : ℂ)^(-s-1)) (Ioi (1 : ℝ)) :=
    q66 (q69 a)
      (fun t ht=>by simpa [Real.rpow_one] using hbd t ht) hs
  have hL:=q120
    (fun t ht=>by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ),(q5 a t-(t : ℂ))*(t : ℂ)^(-s-1) =
      (∫ t in Ioi (1 : ℝ),q5 a t*(t : ℂ)^(-s-1))-1/(s-1):=by
    have hpt:(fun t : ℝ => (q5 a t-(t : ℂ))*(t : ℂ)^(-s-1)) =
        fun t : ℝ => q5 a t*(t : ℂ)^(-s-1)-(t : ℂ)*(t : ℂ)^(-s-1):=by
      funext t; ring
    rw [hpt,integral_sub hstep_int hlin_int,hlin_val]
  rw [hL,hsub_eq]
  field_simp
  ring
end q14.q7
end
noncomputable section
open Complex DirichletCharacter Finset q14
open scoped ArithmeticFunction.vonMangoldt
namespace q14.q41
def q84 (s : ℂ) : ℂ :=
  -deriv riemannZeta s/riemannZeta s
def q39 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s/DirichletCharacter.LFunction χ s
def q13 {q : ℕ} (χ : DirichletCharacter ℂ q):Prop :=
  ∀ a:ZMod q,(χ a).im=0
def q16 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁*q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
theorem q355 {a b : ℝ} (ha : -1≤ a) (hb : -1≤ b) :
    0≤ 1+a+b+a*b:=by
  have h:1+a+b+a*b=(1+a)*(1+b):=by ring
  rw [h]
  exact mul_nonneg (by linarith) (by linarith)
theorem q351 {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : q13 χ) :
    χ⁻¹ = χ := by
  ext a
  have hstar:starRingEnd ℂ (χ a) = χ⁻¹ a:=by
    simpa [RCLike.star_def] using MulChar.star_apply' χ a
  rw [← hstar]
  apply Complex.ext
  · simp
  · simp [hχ a]
theorem q196 {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : q13 χ) :
    χ ^ 2=1:=by
  calc χ ^ 2 = χ⁻¹ * χ := by rw [sq,q351 hχ]
    _ =1:=inv_mul_cancel χ
theorem q182 {q : ℕ} {χ : DirichletCharacter ℂ q} (a:ZMod q) :
    -1≤ (χ a).re∧(χ a).re≤ 1:=by
  have h1 : |(χ a).re| ≤ 1:=(Complex.abs_re_le_norm (χ a)).trans (χ.norm_le_one a)
  exact abs_le.mp h1
theorem q188 {q : ℕ} {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2=1) :
    q13 χ := by
  intro a
  have hinv : χ⁻¹ = χ := by
    have h1 : χ⁻¹ * (χ * χ) = χ⁻¹ * 1:=congrArg (χ⁻¹ * ·) (by simpa [sq] using hsq)
    simpa [mul_assoc] using h1.symm
  have hstar:starRingEnd ℂ (χ a) = χ a:=by
    have h1:starRingEnd ℂ (χ a) = χ⁻¹ a:=by
      simpa [RCLike.star_def] using MulChar.star_apply' χ a
    rw [h1,hinv]
  have him:=congrArg Complex.im hstar
  simp only [Complex.conj_im] at him
  linarith
theorem q138 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) (n : ℕ) :
    q16 χ₁ χ₂ (n:ZMod (q₁*q₂)) = χ₁ (n:ZMod q₁) * χ₂ (n:ZMod q₂):=by
  unfold q16
  rw [MulChar.mul_apply]
  by_cases hcop:Nat.Coprime n (q₁*q₂)
  · have hcop1:Nat.Coprime n q₁:=hcop.coprime_mul_right_right
    have hcop2:Nat.Coprime n q₂:=hcop.coprime_mul_left_right
    have hu:IsUnit (n:ZMod (q₁*q₂)):=(ZMod.isUnit_iff_coprime n (q₁*q₂)).mpr hcop
    have h1:DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ (n:ZMod (q₁*q₂)) =
        χ₁ (n:ZMod q₁):=by
      obtain ⟨u,hu_eq⟩ := hu
      rw [← hu_eq,DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) u,
        hu_eq,ZMod.cast_natCast (dvd_mul_right q₁ q₂)]
    have h2:DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ (n:ZMod (q₁*q₂)) =
        χ₂ (n:ZMod q₂):=by
      obtain ⟨u,hu_eq⟩ := hu
      rw [← hu_eq,DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) u,
        hu_eq,ZMod.cast_natCast (dvd_mul_left q₂ q₁)]
    rw [h1,h2]
  · have hnu:¬ IsUnit (n:ZMod (q₁*q₂)) :=
      fun hu=>hcop ((ZMod.isUnit_iff_coprime n (q₁*q₂)).mp hu)
    rw [MulChar.map_nonunit _ hnu,MulChar.map_nonunit _ hnu,zero_mul]
    by_cases h1:Nat.Coprime n q₁
    · have h2:¬ Nat.Coprime n q₂:=fun h2=>hcop (h1.mul_right h2)
      have hnu2:¬ IsUnit (n:ZMod q₂):=fun hu=>h2 ((ZMod.isUnit_iff_coprime n q₂).mp hu)
      rw [MulChar.map_nonunit _ hnu2,mul_zero]
    · have hnu1:¬ IsUnit (n:ZMod q₁):=fun hu=>h1 ((ZMod.isUnit_iff_coprime n q₁).mp hu)
      rw [MulChar.map_nonunit _ hnu1,zero_mul]
private lemma q197 {d N : ℕ} [NeZero d] [NeZero N] (hd:d∣N)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) :
    q9.of (DirichletCharacter.changeLevel hd χ)=q9.mk d χ hprim:=by
  set η : DirichletCharacter ℂ N:=DirichletCharacter.changeLevel hd χ
  have hcond : η.conductor=d:=(DirichletCharacter.conductor_changeLevel χ hd).trans hprim
  have:NeZero η.conductor:=⟨η.conductor_ne_zero⟩
  have aux:∀ (e : ℕ) [NeZero e] (φ : DirichletCharacter ℂ e) (he:e∣N) (hed:e=d)
      (hφ : DirichletCharacter.changeLevel he φ = DirichletCharacter.changeLevel hd χ)
      (hp : φ.IsPrimitive),q9.mk e φ hp=q9.mk d χ hprim:=by
    intro e _ φ he hed hφ hp
    subst hed
    have hq : φ = χ := DirichletCharacter.changeLevel_injective hd hφ
    subst hq
    rfl
  exact aux η.conductor η.primitiveCharacter η.conductor_dvd_level hcond
    η.changeLevel_primitiveCharacter η.primitiveCharacter_isPrimitive
theorem q168 {ψ₁ ψ₂:q9}
    (h1 : ψ₁.IsReal) (hne : ψ₁ ≠ ψ₂) :
    q16 ψ₁.χ ψ₂.χ ≠ 1:=by
  intro hprod
  unfold q16 at hprod
  have hsq1:DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ *
      DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ = 1:=by
    rw [← map_mul,← sq,q196 h1,map_one]
  have heq :
      DirichletCharacter.changeLevel (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ =
        DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ := by
    calc DirichletCharacter.changeLevel (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ
        = 1*DirichletCharacter.changeLevel (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ := (one_mul _).symm
      _ =(DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ *
            DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ) *
            DirichletCharacter.changeLevel (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ := by rw [hsq1]
      _ =DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ *
            (DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ *
              DirichletCharacter.changeLevel (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ):=mul_assoc _ _ _
      _ =DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ * 1:=by rw [hprod]
      _ =DirichletCharacter.changeLevel (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ := mul_one _
  have hof:=congrArg q9.of heq
  rw [q197 (dvd_mul_left ψ₂.N ψ₁.N) ψ₂.χ ψ₂.prim,
      q197 (dvd_mul_right ψ₁.N ψ₂.N) ψ₁.χ ψ₁.prim] at hof
  exact hne hof.symm
theorem q183 {s : ℂ} (hs:1< s.re) :
    q84 s=LSeries (fun n=>(Λ n : ℂ)) s :=
  (q14.q275 hs).symm
theorem q100 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs:1< s.re) :
    q39 χ s=LSeries (fun n => χ n*(Λ n : ℂ)) s :=
  (q14.q269 χ hs).symm
private lemma q320 {f : ℕ → ℂ} (hf:Summable f)
    (hre:∀ n,0≤ (f n).re):0≤ (∑' n,f n).re:=by
  have hsum_re:Summable (fun n=>(f n).re):=Complex.reCLM.summable hf
  have heq:(∑' n,f n).re = ∑' n,(f n).re:=by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre
theorem q284 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) {σ : ℝ} (hσ : 1 < σ) :
    0≤ (q84 (σ : ℂ)).re+(q39 χ₁ (σ : ℂ)).re +
        (q39 χ₂ (σ : ℂ)).re+(q39 (q16 χ₁ χ₂) (σ : ℂ)).re:=by
  have hs:1< (σ : ℂ).re:=by simpa using hσ
  rw [q183 hs,q100 χ₁ hs,
      q100 χ₂ hs,q100 (q16 χ₁ χ₂) hs]
  have hsumZ:LSeriesSummable (fun n=>(Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum1:LSeriesSummable (fun n => χ₁ n*(Λ n : ℂ)) (σ : ℂ) :=
    χ₁.LSeriesSummable_twist_vonMangoldt hs
  have hsum2:LSeriesSummable (fun n => χ₂ n*(Λ n : ℂ)) (σ : ℂ) :=
    χ₂.LSeriesSummable_twist_vonMangoldt hs
  have hsum12:LSeriesSummable (fun n=>(q16 χ₁ χ₂) n*(Λ n : ℂ)) (σ : ℂ) :=
    (q16 χ₁ χ₂).LSeriesSummable_twist_vonMangoldt hs
  rw [← Complex.add_re,← Complex.add_re,← Complex.add_re]
  unfold LSeries
  have hsumZ1:Summable (fun n=>LSeries.term (fun m=>(Λ m : ℂ)) (σ : ℂ) n +
      LSeries.term (fun m => χ₁ m*(Λ m : ℂ)) (σ : ℂ) n):=Summable.add hsumZ hsum1
  have hsumZ12:Summable (fun n=>(LSeries.term (fun m=>(Λ m : ℂ)) (σ : ℂ) n +
      LSeries.term (fun m => χ₁ m*(Λ m : ℂ)) (σ : ℂ) n) +
      LSeries.term (fun m => χ₂ m*(Λ m : ℂ)) (σ : ℂ) n):=Summable.add hsumZ1 hsum2
  rw [← Summable.tsum_add hsumZ hsum1,← Summable.tsum_add hsumZ1 hsum2,
      ← Summable.tsum_add hsumZ12 hsum12]
  refine q320 (Summable.add hsumZ12 hsum12) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term,hn.ne',↓reduceIte]
    have hnR:(0 : ℝ)< (n : ℝ):=by exact_mod_cast hn
    have hcpow:((n : ℂ)^(σ : ℂ))=(((n : ℝ) ^ σ : ℝ) : ℂ):=by
      rw [← Complex.ofReal_natCast,Complex.ofReal_cpow hnR.le]
    rw [hcpow,q138]
    have hfac :
        (Λ n : ℂ)/(((n : ℝ) ^ σ : ℝ) : ℂ) +
            χ₁ (n:ZMod q₁)*(Λ n : ℂ)/(((n : ℝ) ^ σ : ℝ) : ℂ) +
            χ₂ (n:ZMod q₂)*(Λ n : ℂ)/(((n : ℝ) ^ σ : ℝ) : ℂ) +
            χ₁ (n:ZMod q₁) * χ₂ (n:ZMod q₂)*(Λ n : ℂ)/(((n : ℝ) ^ σ : ℝ) : ℂ) =
          (((Λ n/(n : ℝ) ^ σ : ℝ) : ℂ)) *
            (1 + χ₁ (n:ZMod q₁) + χ₂ (n:ZMod q₂) + χ₁ (n:ZMod q₁) * χ₂ (n:ZMod q₂)):=by
      push_cast; ring
    rw [hfac,Complex.re_ofReal_mul]
    have hre :
        (1 + χ₁ (n:ZMod q₁) + χ₂ (n:ZMod q₂) + χ₁ (n:ZMod q₁) * χ₂ (n:ZMod q₂)).re =
          1+(χ₁ (n:ZMod q₁)).re+(χ₂ (n:ZMod q₂)).re +
            (χ₁ (n:ZMod q₁)).re*(χ₂ (n:ZMod q₂)).re:=by
      simp [Complex.mul_re,h1 (n:ZMod q₁),h2 (n:ZMod q₂)]
    rw [hre]
    exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ))
      (q355
        (q182 (χ := χ₁) (n:ZMod q₁)).1
        (q182 (χ := χ₂) (n:ZMod q₂)).1)
end q14.q41
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace q14.q35
theorem q318 {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR:0< R) (hrR:r< R)
    (hf:DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre:∀ w∈Metric.ball z₀ R,(f w).re≤ M)
    (hz : ‖z-z₀‖ ≤ r) :
    ‖f z-f z₀‖ ≤ (2*r/(R-r))*(M-(f z₀).re):=by
  have hz_ball:z-z₀∈Metric.ball (0 : ℂ) R:=by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem:z₀∈Metric.ball z₀ R:=Metric.mem_ball_self hR
  have hA_nonneg:0≤ M-(f z₀).re:=sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w=>f (z₀+w)-f z₀
  have hg_diff:DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R):=by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball,dist_eq_norm] using hw
  have hg0:g 0=0:=by simp [g]
  have hε : ∀ ε : ℝ,0 < ε →
      ‖f z-f z₀‖ ≤ (2*r/(R-r))*(M-(f z₀).re + ε):=by
    intro ε hε0
    have hM':0< M-(f z₀).re + ε := by linarith
    have hmaps:Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re≤ M-(f z₀).re + ε}:=by
      intro w hw
      have hw':z₀+w∈Metric.ball z₀ R:=by
        rw [Metric.mem_ball,dist_zero_right] at hw
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
        exact hw
      show (f (z₀+w)-f z₀).re≤ M-(f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀+w) hw']
    have hbc:=Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz:g (z-z₀)=f z-f z₀:=by simp [g]
    rw [hgz] at hbc
    have hmono:2*(M-(f z₀).re + ε) * ‖z-z₀‖ / (R - ‖z-z₀‖) ≤
        (2*r/(R-r))*(M-(f z₀).re + ε):=by
      have hden1:0< R - ‖z-z₀‖ := by linarith
      have hden2:0< R-r:=by linarith
      have h1 : ‖z-z₀‖ / (R - ‖z-z₀‖)≤ r/(R-r):=by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z-z₀)]
      have h2:=mul_le_mul_of_nonneg_left h1 (by linarith:0≤ 2*(M-(f z₀).re + ε))
      linarith [show 2*(M-(f z₀).re + ε)*(‖z-z₀‖ / (R - ‖z-z₀‖)) =
          2*(M-(f z₀).re + ε) * ‖z-z₀‖ / (R - ‖z-z₀‖) by ring,
        show 2*(M-(f z₀).re + ε)*(r/(R-r)) =
          (2*r/(R-r))*(M-(f z₀).re + ε) by ring]
    exact hbc.trans hmono
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z-f z₀‖ - (2*r/(R-r))*(M-(f z₀).re)
  have hgap:0< gap:=sub_pos.mpr hlt
  have hr_nonneg:0≤ r:=le_trans (norm_nonneg (z-z₀)) hz
  have hcoeff_nonneg:0≤ 2*r/(R-r):=div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap/(2*(2*r/(R-r)+1))
  have hε0:0 < ε := by positivity
  have hbd:=hε ε hε0
  have hmul:(2*r/(R-r)) * ε ≤ gap/2:=by
    dsimp only [ε]
    have hden:0< 2*(2*r/(R-r)+1):=by positivity
    rw [mul_div_assoc',div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2*r/(R-r))*(M-(f z₀).re + ε) =
      (2*r/(R-r))*(M-(f z₀).re)+(2*r/(R-r)) * ε by ring]
theorem q298 {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR:0< R)
    (hf:DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre:∀ w∈Metric.ball z₀ R,(f w).re≤ M) :
    ‖deriv f z₀‖ ≤ (2/R)*(M-(f z₀).re):=by
  have hd:HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim:Tendsto (fun t : ℝ => ‖(f (z₀+(t : ℂ))-f z₀)/(t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖):=by
    have h1:Tendsto (fun w : ℂ => (f (z₀+w)-f z₀)/w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)):=by
      have hs:=hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2:Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)):=by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs:Tendsto (fun t : ℝ => (2/(R-t))*(M-(f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2/R)*(M-(f z₀).re))):=by
    have hcont:ContinuousAt (fun t : ℝ => (2/(R-t))*(M-(f z₀).re)) 0:=by
      have hsub:ContinuousAt (fun t : ℝ => R-t) 0:=continuousAt_const.sub continuousAt_id
      have hne:R-(0 : ℝ)≠0:=by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0:0< t:=ht.1
  have htR:t< R:=ht.2
  have hbc:=q318 hR htR hf hre
    (z:=z₀+(t : ℂ)) (r:=t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht0.le,div_le_iff₀ ht0]
  have hmul:(2/(R-t))*(M-(f z₀).re)*t=(2*t/(R-t))*(M-(f z₀).re):=by
    ring
  linarith
def q12 (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ)*(z - ρ)/((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))
lemma q122 {s₀ ρ z : ℂ} {R : ℝ}
    (hR:0< R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z-s₀‖ ≤ R) :
    (R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀)≠0:=by
  intro h0
  have heq:(R : ℂ)^2=starRingEnd ℂ (ρ - s₀)*(z-s₀):=sub_eq_zero.mp h0
  have hn:=congrArg norm heq
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_mul,Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z-s₀‖ < R^2:=by nlinarith [norm_nonneg (ρ - s₀),norm_nonneg (z-s₀)]
  linarith
theorem q285 {s₀ ρ z : ℂ} {R : ℝ}
    (hR:0< R) (hρ : ‖ρ - s₀‖ < R) (hz:z∈Metric.sphere s₀ R) :
    ‖q12 s₀ R ρ z‖ = 1:=by
  rw [Metric.mem_sphere,dist_eq_norm] at hz
  have hden:=q122 hR hρ hz.le
  unfold q12
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hsq : ‖(R : ℂ)*(z - ρ)‖ ^ 2 = ‖(R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀)‖ ^ 2:=by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z-s₀
    have hzr:z - ρ = w-a:=by simp [a,w]
    have hw_sq:Complex.normSq w=R^2:=by
      rw [Complex.normSq_eq_norm_sq,hz]
    rw [hzr,map_mul,Complex.normSq_ofReal]
    have h1:Complex.normSq (w-a)=Complex.normSq w-2*(w*starRingEnd ℂ a).re+Complex.normSq a:=by
      rw [Complex.normSq_sub,Complex.normSq_apply,Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2:Complex.normSq ((R : ℂ)^2-starRingEnd ℂ a*w) =
        R^4-2*R^2*(w*starRingEnd ℂ a).re+Complex.normSq a*Complex.normSq w:=by
      rw [Complex.normSq_sub,map_pow,Complex.normSq_ofReal,map_mul,Complex.normSq_conj]
      have hre:((R : ℂ)^2*starRingEnd ℂ (starRingEnd ℂ a*w)).re =
          R^2*(w*starRingEnd ℂ a).re:=by
        rw [map_mul,Complex.conj_conj]
        have hR2:((R : ℂ)^2)=((R^2 : ℝ) : ℂ):=by push_cast; rfl
        rw [hR2,Complex.re_ofReal_mul]
        have hconj:(a*starRingEnd ℂ w).re=(w*starRingEnd ℂ a).re:=by
          have:=Complex.conj_re (a*starRingEnd ℂ w)
          rw [map_mul,Complex.conj_conj,mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1,h2,hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ)*(z - ρ)),
    norm_nonneg ((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))]
theorem q125 {s₀ ρ : ℂ} {R : ℝ} (hR:0< R) :
    q12 s₀ R ρ s₀ = -(ρ - s₀)/(R : ℂ):=by
  unfold q12
  have hRne:(R : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self,mul_zero,sub_zero]
  field_simp [hRne]
  ring
theorem q184 {s₀ ρ : ℂ} {R : ℝ} (hR:0< R) :
    ‖q12 s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R:=by
  rw [q125 hR,norm_div,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg hR.le]
theorem q119 {s₀ ρ : ℂ} {R : ℝ} (hR:0< R) :
    HasDerivAt (q12 s₀ R ρ)
      (1/(R : ℂ)-(ρ - s₀)*starRingEnd ℂ (ρ - s₀)/(R : ℂ)^3) s₀:=by
  have hRne:(R : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum:HasDerivAt (fun z : ℂ => (R : ℂ)*(z - ρ)) (R : ℂ) s₀:=by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden:HasDerivAt (fun z : ℂ => (R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀:=by
    have h1:=((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ)^2)).fun_sub h1
  have hden_ne:(R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(s₀-s₀)≠0:=by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self,mul_zero,sub_zero]
  field_simp [hRne]
  ring
theorem q307 {s₀ ρ : ℂ} {R : ℝ} (hR:0< R) (hne : ρ ≠ s₀) :
    deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀ =
      1/(s₀ - ρ)-starRingEnd ℂ (s₀ - ρ)/(R : ℂ)^2:=by
  rw [(q119 hR).deriv,q125 hR]
  have hRne:(R : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub:s₀ - ρ ≠ 0:=sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀≠0:=sub_ne_zero.mpr hne
  have hneg:starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ):=by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne,hsub,hsub']
  ring
theorem q94 {s₀ ρ : ℂ} {R : ℝ} (hR:0< R) (hne : ρ ≠ s₀) :
    (deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀).re =
      (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2):=by
  rw [q307 hR hne,Complex.sub_re,one_div,Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2:((R : ℂ)^2)=((R^2 : ℝ) : ℂ):=by push_cast; rfl
  rw [hR2,Complex.div_ofReal_re,Complex.conj_re]
  ring
lemma q169 {s₀ ρ : ℂ} {R : ℝ}
    (hR:0< R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re≤ s₀.re) :
    0≤ (deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀).re:=by
  rw [q94 hR hne]
  have hpos:0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R:=by rwa [norm_sub_rev]
  have h1:1/R^2≤ 1 / ‖s₀ - ρ‖ ^ 2:=by
    rw [one_div,one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)
set_option maxHeartbeats 2000000 in
theorem q312 {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr:0< r) (hrR:r< R)
    (hg:AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0:g s₀≠0)
    (hM₀:∀ z∈Metric.sphere s₀ R,‖g z‖ ≤ M₀) :
    ∃ (L:List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L,ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀∧g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r,g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z∈Metric.closedBall s₀ r,h z≠0) ∧
      (∀ z∈Metric.closedBall s₀ R,
        g z=h z*(L.map (fun ρ => q12 s₀ R ρ z)).prod) ∧
      (∀ z∈Metric.closedBall s₀ R,‖h z‖ ≤ M₀):=by
  have hR:0< R:=lt_trans hr hrR
  set q : ℝ := R/r with hq_def
  have hq1:1< q:=(one_lt_div hr).mpr hrR
  have hg0_pos:0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  obtain ⟨N,hN⟩ : ∃ N : ℕ,M₀ < ‖g s₀‖ * q^N:=by
    have hev:=(tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N,hN⟩ := hev.exists
    exact ⟨N,by have:=(div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub:frontier (Metric.ball s₀ R)⊆Metric.sphere s₀ R:=by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl:z∈Metric.closedBall s₀ R:=by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot:z∉Metric.ball s₀ R:=by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball,not_lt] at hnot
    exact le_antisymm hcl hnot
  have hpeel:∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀≠0 →
      (∀ z∈Metric.sphere s₀ R,‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q^n →
      ∃ (L:List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L,ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z∈Metric.closedBall s₀ r,h z≠0) ∧
        (∀ z∈Metric.closedBall s₀ R,
          f z=h z*(L.map (fun ρ => q12 s₀ R ρ z)).prod) ∧
        (∀ z∈Metric.closedBall s₀ R,‖h z‖ ≤ M₀):=by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero,mul_one] at hlt
      have hdc:DiffContOnCl ℂ f (Metric.ball s₀ R):=by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn,?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax:=Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz=>hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz:∀ z∈Metric.closedBall s₀ r,f z≠0
      ·
        have hdc:DiffContOnCl ℂ f (Metric.ball s₀ R):=by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn,?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax:∀ z∈Metric.closedBall s₀ R,‖f z‖ ≤ M₀:=fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw=>hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[],f,by simp,hf,hnz,fun z _ =>by simp,hmax⟩
      ·
        push Not at hnz
        obtain ⟨ρ,hρ_mem,hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀:=fun h=>hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R:=lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R : ℂ))*dslope f ρ z
        have hf₁_an:AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R):=by
          have hopen_ex:∃ U:Set ℂ,IsOpen U∧Metric.closedBall s₀ R⊆U ∧
              DifferentiableOn ℂ f U:=by
            refine ⟨{z | AnalyticAt ℂ f z},isOpen_analyticAt ℂ f,fun z hz=>hf z hz,
              fun z hz=>hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U,hU_open,hU_sub,hfU⟩ := hopen_ex
          have hρU:U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU:DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an:AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an:AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R : ℂ))
              (Metric.closedBall s₀ R):=by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ =>Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac:∀ z∈Metric.closedBall s₀ R,f z=f₁ z*q12 s₀ R ρ z:=by
          intro z hz
          have hRne:(R : ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
          have hden:=q122 hR hρ_lt
            (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
          have hds_eq:(z - ρ)*dslope f ρ z=f z:=by
            have:=sub_smul_dslope f ρ z
            rw [hρ_zero,sub_zero,smul_eq_mul] at this
            exact this
          dsimp only [f₁,q12]
          calc f z=(z - ρ)*dslope f ρ z:=hds_eq.symm
            _ =(((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R : ℂ)*dslope f ρ z) *
                ((R : ℂ)*(z - ρ)/((R : ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))):=by
                field_simp [hRne,hden]
        have hf₁0:f₁ s₀≠0:=by
          intro h0
          have:=hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0,zero_mul] at this
          exact hf0 this
        have hf₁M:∀ z∈Metric.sphere s₀ R,‖f₁ z‖ ≤ M₀:=by
          intro z hz
          have h1:=congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul,q285 hR hρ_lt hz,mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1:=congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul,q184 hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R≤ r/R:=div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r/R):=by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def,mul_div_assoc',div_le_iff₀ hr]
          have h3:=mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r/R)*R = ‖f₁ s₀‖ * r:=by field_simp [hR.ne']
          linarith
        have hlt₁:M₀ < ‖f₁ s₀‖ * q^k:=by
          have hq_pow_nonneg:0≤ q^k:=pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q^(k+1):=hlt
            _ =(‖f s₀‖ * q)*q^k:=by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q^k:=mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁,h,hL₁,hh_an,hh_nz,hh_eq,hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁,h,?_,hh_an,hh_nz,?_,hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem,hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz,hh_eq z hz,List.map_cons,List.prod_cons]
          ring
  obtain ⟨L,h,hL,hh_an,hh_nz,hh_eq,hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L,h,?_,?_,hh_an,hh_nz,hh_eq,hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem,hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem,hρ_ne,?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac:q12 s₀ R ρ ρ = 0:=by simp [q12]
    have hprod_zero:(L.map (fun w=>q12 s₀ R w ρ)).prod=0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ,hρ,hzero_fac⟩)
    rw [hprod_zero,mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod:=hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0:(L.map (fun w=>q12 s₀ R w ρ)).prod=0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w,hwL,hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden:=q122 hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall,dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold q12 at hBw
    have hnum:(R : ℂ)*(ρ - w)=0:=(div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w:=sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL
set_option maxHeartbeats 2000000 in
theorem q301 {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH:DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz:z∈Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1,(w-s₀)*H (s₀+(u : ℂ)*(w-s₀))) (H z) z:=by
  have hH_an:AnalyticOnNhd ℂ H (Metric.ball s₀ r):=hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont:ContinuousOn H (Metric.ball s₀ r):=hH_an.continuousOn
  have hH'_an:AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r):=fun w hw=>(hH_an w hw).deriv
  have hH'_cont:ContinuousOn (deriv H) (Metric.ball s₀ r):=hH'_an.continuousOn
  set δ : ℝ := (r - ‖z-s₀‖)/2 with hδ_def
  have hδ0:0 < δ := by
    rw [Metric.mem_ball,dist_eq_norm] at hz
    linarith
  have hmem_ball:∀ w∈Metric.closedBall z δ,∀ u∈Set.Icc (0 : ℝ) 1,
      s₀+(u : ℂ)*(w-s₀)∈Metric.ball s₀ r:=by
    intro w hw u hu
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w-s₀‖ ≤ ‖z-s₀‖ + δ := by
      have htri:=norm_add_le (w-z) (z-s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z-s₀‖ + δ < r:=by
      rw [Metric.mem_ball,dist_eq_norm] at hz; linarith
    calc u * ‖w-s₀‖ ≤ 1 * ‖w-s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w-s₀‖ := one_mul _
      _ ≤ ‖z-s₀‖ + δ := hws
      _ < r:=hlt
  set Φ : ℂ × ℝ → ℂ := fun p=>s₀+(p.2 : ℂ)*(p.1-s₀)
  have hΦ_cont:Continuous Φ := by fun_prop
  set K:Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp:IsCompact K:=((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub:K⊆Metric.ball s₀ r:=by
    rintro _ ⟨⟨w,u⟩,⟨hw,hu⟩,rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁,hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂,hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z-s₀‖ + δ) * |M₂|
  have hstep:HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1,(w-s₀)*H (s₀+(u : ℂ)*(w-s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀+(u : ℂ)*(z-s₀))+(z-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(z-s₀))))) z:=by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun w u=>(w-s₀)*H (s₀+(u : ℂ)*(w-s₀)))
      (F':=fun w u=>H (s₀+(u : ℂ)*(w-s₀)) +
        (w-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(w-s₀))))
      (bound:=fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c:=B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw:ContinuousOn (fun u : ℝ => (w-s₀)*H (s₀+(u : ℂ)*(w-s₀))) (Set.uIcc 0 1):=by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz:ContinuousOn (fun u : ℝ => (z-s₀)*H (s₀+(u : ℂ)*(z-s₀))) (Set.uIcc 0 1):=by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz':ContinuousOn (fun u : ℝ =>
          H (s₀+(u : ℂ)*(z-s₀)) +
            (z-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(z-s₀)))) (Set.uIcc 0 1):=by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp:ContinuousOn (fun u : ℝ => s₀+(u : ℂ)*(z-s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu=>hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu=>hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc:u∈Set.Icc (0 : ℝ) 1:=⟨hu.1.le,hu.2⟩
      have hw_cb:w∈Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem:s₀+(u : ℂ)*(w-s₀)∈K :=
        ⟨(w,u),⟨hw_cb,hu_cc⟩,rfl⟩
      have h1 : ‖H (s₀+(u : ℂ)*(w-s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀+(u : ℂ)*(w-s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w-s₀‖ ≤ ‖z-s₀‖ + δ := by
        have htri:=norm_add_le (w-z) (z-s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall,dist_eq_norm] at hw_cb
        linarith
      have huM2:u * ‖deriv H (s₀+(u : ℂ)*(w-s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀+(u : ℂ)*(w-s₀)) +
              (w-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(w-s₀)))‖
          ≤ ‖H (s₀+(u : ℂ)*(w-s₀))‖ +
            ‖w-s₀‖ * (u * ‖deriv H (s₀+(u : ℂ)*(w-s₀))‖):=by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z-s₀‖ + δ)*(1 * |M₂|):=by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ =B:=by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc:u∈Set.Icc (0 : ℝ) 1:=⟨hu.1.le,hu.2⟩
      have hmem:=hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at:HasDerivAt H (deriv H (s₀+(u : ℂ)*(w-s₀))) (s₀+(u : ℂ)*(w-s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin:HasDerivAt (fun x : ℂ => s₀+(u : ℂ)*(x-s₀)) (u : ℂ) w:=by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp:=hH_at.comp w hlin
      have hmul:=((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀+(u : ℂ)*(z-s₀))+(z-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(z-s₀)))) =
      H z:=by
    have hderiv_u:∀ u∈Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ)*H (s₀+(t : ℂ)*(z-s₀)))
          (H (s₀+(u : ℂ)*(z-s₀))+(z-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(z-s₀)))) u:=by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem:=hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at:HasDerivAt H (deriv H (s₀+(u : ℂ)*(z-s₀))) (s₀+(u : ℂ)*(z-s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin:HasDerivAt (fun t : ℝ => s₀+(t : ℂ)*(z-s₀)) (z-s₀) u:=by
        have hof:HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u:=(hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z-s₀))
      have hcomp:HasDerivAt (fun t : ℝ => H (s₀+(t : ℂ)*(z-s₀)))
          (deriv H (s₀+(u : ℂ)*(z-s₀))*(z-s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof:HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u:=(hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u:ContinuousOn (fun u : ℝ =>
        H (s₀+(u : ℂ)*(z-s₀))+(z-s₀)*((u : ℂ)*deriv H (s₀+(u : ℂ)*(z-s₀))))
        (Set.uIcc 0 1):=by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp:ContinuousOn (fun u : ℝ => s₀+(u : ℂ)*(z-s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu=>hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu=>hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep
theorem q321 {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr:0< r)
    (hh:DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz:∀ z∈Metric.ball s₀ r,h z≠0) :
    ∃ L : ℂ → ℂ,L s₀=0 ∧
      (∀ z∈Metric.ball s₀ r,HasDerivAt L (deriv h z/h z) z) ∧
      (∀ z∈Metric.ball s₀ r,cexp (L z)=h z/h s₀):=by
  set H : ℂ → ℂ := fun z=>deriv h z/h z
  have hH_diff:DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1,(w-s₀)*H (s₀+(u : ℂ)*(w-s₀))
  have hL0:L s₀=0:=by simp [L]
  have hL_deriv:∀ z∈Metric.ball s₀ r,HasDerivAt L (H z) z :=
    fun z hz=>q301 hH_diff hz
  refine ⟨L,hL0,hL_deriv,fun z hz => ?_⟩
  set q : ℂ → ℂ := fun w=>h w*cexp (-L w)
  have hq_deriv:∀ w∈Metric.ball s₀ r,HasDerivAt q 0 w:=by
    intro w hw
    have hh_at:HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at:HasDerivAt L (deriv h w/h w) w:=hL_deriv w hw
    have hexp:HasDerivAt (fun x=>cexp (-L x)) (cexp (-L w) * -(deriv h w/h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne:=hnz w hw
    field_simp [hne]
    ring
  have hq_const:q z=q s₀:=by
    have hconv:Convex ℝ (Metric.ball s₀ r):=convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw=>((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀:q s₀=h s₀:=by simp [q,hL0]
  have hhz₀:h s₀≠0:=hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul:h z=h s₀*cexp (L z):=by
    calc h z=(h z*cexp (-L z))*cexp (L z):=by
          rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
      _ =h s₀*cexp (L z):=by rw [hq_const]
  rw [hmul,mul_div_cancel_left₀ _ hhz₀]
private lemma q313 {s₀ : ℂ} {L:List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd:∀ ρ ∈ L,HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz:∀ ρ ∈ L,F ρ s₀≠0) :
    HasDerivAt (fun z=>(L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod*(L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀:=by
  induction L with
  | nil=>simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d:HasDerivAt (F a) (F' a) s₀:=hd a (List.mem_cons_self ..)
    have ha_nz:F a s₀≠0:=hnz a (List.mem_cons_self ..)
    have ht_ih:=ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun:(fun z=>((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z=>F a z*(t.map (fun ρ => F ρ z)).prod:=by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    field_simp [ha_nz]
set_option maxHeartbeats 2000000 in
theorem q189 {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr:0< r) (hrR:r< R) (hM:1≤ M)
    (hg:AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0:g s₀≠0)
    (hbd:∀ z∈Metric.closedBall s₀ R,‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L:List ℂ,
      (∀ ρ ∈ L,ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀∧g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r,g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀/g s₀).re ≤
        (2/r)*Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2))).sum:=by
  have hR:0< R:=lt_trans hr hrR
  obtain ⟨L,h,hL,hL_cov,hh_an,hh_nz,hh_eq,hh_M⟩ :=
    q312 hr hrR hg hg0
      (fun z hz=>hbd z (Metric.sphere_subset_closedBall hz))
  have hprod_le_one : ‖(L.map (fun ρ => q12 s₀ R ρ s₀)).prod‖ ≤ 1:=by
    have haux:∀ (l:List ℂ),(∀ ρ ∈ l,‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => q12 s₀ R ρ s₀)).prod‖ ≤ 1:=by
      intro l
      induction l with
      | nil=>intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons,List.prod_cons,norm_mul]
        have ha : ‖q12 s₀ R a s₀‖ ≤ 1:=by
          rw [q184 hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht:=ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (q12 s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => q12 s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r:=by simpa [Metric.mem_closedBall,dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1:=congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne:h s₀≠0:=hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos:0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  have hh_diff:DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log,hLog0,hLog_d,hLog_exp⟩ :=
    q321 hr hh_diff (fun z hz=>hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff:DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz=>(hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re:∀ z∈Metric.ball s₀ r,(Log z).re≤ Real.log M:=by
    intro z hz
    have h1:Real.exp (Log z).re = ‖h z/h s₀‖ := by
      rw [← Complex.norm_exp,hLog_exp z hz]
    have h2 : ‖h z/h s₀‖ ≤ M:=by
      rw [norm_div,div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0:0≤ M:=by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3:(Log z).re=Real.log ‖h z/h s₀‖ := by
      rw [← h1,Real.log_exp]
    rw [h3]
    have hpos:0 < ‖h z/h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀/h s₀‖ ≤ (2/r)*Real.log M:=by
    have h1:=q298 hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv,hLog0,Complex.zero_re,sub_zero] at h1
    exact h1
  have hB_nz:∀ ρ ∈ L,q12 s₀ R ρ s₀≠0:=by
    intro ρ hρ
    rw [q125 hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d:=q313 (s₀:=s₀) (L:=L)
    (F:=fun ρ z=>q12 s₀ R ρ z)
    (F':=fun ρ => deriv (q12 s₀ R ρ) s₀)
    (fun ρ _ =>(q119 hR).congr_deriv
      (q119 hR).deriv.symm)
    hB_nz
  have hh_at:HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d:=hh_at.fun_mul hP_d
  have hEq_nhds:g =ᶠ[𝓝 s₀] fun z=>h z*(L.map (fun ρ => q12 s₀ R ρ z)).prod:=by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d:deriv g s₀ =
      deriv h s₀*(L.map (fun ρ => q12 s₀ R ρ s₀)).prod +
      h s₀*((L.map (fun ρ => q12 s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀)).sum):=by
    rw [hEq_nhds.deriv_eq,hmul_d.deriv]
  have hP_ne:(L.map (fun ρ => q12 s₀ R ρ s₀)).prod≠0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ,hρL,h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd:deriv g s₀/g s₀ =
      deriv h s₀/h s₀ +
        (L.map (fun ρ => deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀)).sum:=by
    rw [hg_d,hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne,hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2))).sum:=by
    have hmap_re:∀ (l:List ℂ),(∀ ρ ∈ l,ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (q12 s₀ R ρ) s₀/q12 s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2))).sum:=by
      intro l
      induction l with
      | nil=>intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons,List.sum_cons,Complex.add_re]
        rw [q94 hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le:(-(deriv h s₀/h s₀)).re≤ (2/r)*Real.log M:=by
    rw [Complex.neg_re]
    have h1:=(abs_le.mp (Complex.abs_re_le_norm (deriv h s₀/h s₀))).1
    linarith
  refine ⟨L,hL,hL_cov,?_⟩
  have hneg_eq : -deriv g s₀/g s₀ = -(deriv g s₀/g s₀):=by ring
  rw [hneg_eq,hlogd,neg_add,Complex.add_re,Complex.neg_re,Complex.neg_re,hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith
theorem q356 {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr:0< r) (hrR:r< R) (hM:1≤ M)
    (hg:AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0:g s₀≠0)
    (hbd:∀ z∈Metric.closedBall s₀ R,‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros:∀ ρ ∈ Metric.closedBall s₀ r,g ρ = 0 → ρ.re≤ s₀.re) :
    (-deriv g s₀/g s₀).re≤ (2/r)*Real.log M:=by
  have hR:0< R:=lt_trans hr hrR
  obtain ⟨L,hL,_,hle⟩ := q189 hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0≤ (L.map (fun ρ => (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2))).sum:=by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ,hρL,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem,hρ_ne,hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R:=lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hρ_mem) hrR
    rw [← q94 hR hρ_ne]
    exact q169 hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith
theorem q179 {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr:0< r) (hrR:r< R) (hM:1≤ M)
    (hg:AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0:g s₀≠0)
    (hbd:∀ z∈Metric.closedBall s₀ R,‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros:∀ ρ ∈ Metric.closedBall s₀ r,g ρ = 0 → ρ.re≤ s₀.re)
    (hρ₀_mem : ρ₀∈Metric.closedBall s₀ r) (hρ₀_zero:g ρ₀=0) :
    (-deriv g s₀/g s₀).re ≤
      (2/r)*Real.log M+(s₀ - ρ₀).re/R^2-(1/(s₀ - ρ₀)).re:=by
  have hR:0< R:=lt_trans hr hrR
  obtain ⟨L,hL,hL_cov,hle⟩ := q189 hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀∈L:=hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re*(1 / ‖s₀ - ρ‖ ^ 2-1/R^2)
  have hφ_nonneg:∀ ρ ∈ L,0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem,hρ_ne,hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R:=lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← q94 hR hρ_ne]
    exact q169 hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀≤ (L.map φ).sum:=by
    have haux:∀ (l:List ℂ),(∀ ρ ∈ l,0 ≤ φ ρ) → ρ₀∈l → φ ρ₀≤ (l.map φ).sum:=by
      intro l
      induction l with
      | nil=>intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn:0≤ (t.map φ).sum:=List.sum_nonneg fun x hx=>by
            obtain ⟨ρ,hρt,rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn:0 ≤ φ a:=hl a (List.mem_cons_self ..)
          have hih:=ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀=(1/(s₀ - ρ₀)).re-(s₀ - ρ₀).re/R^2:=by
    dsimp only [φ]
    have hre1:(1/(s₀ - ρ₀)).re=(s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2:=by
      rw [one_div,Complex.inv_re,Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith
def q6 (t : ℝ) : ℝ := t-(⌊t⌋₊ : ℝ)
lemma q50 {t : ℝ} (ht:0≤ t):0≤ q6 t :=
  sub_nonneg.mpr (Nat.floor_le ht)
lemma q51 (t : ℝ):q6 t< 1:=by
  unfold q6
  linarith [Nat.lt_floor_add_one t]
lemma q82 {t : ℝ} (ht:0≤ t) : ‖((q6 t : ℝ) : ℂ)‖ ≤ 1:=by
  rw [Complex.norm_real,Real.norm_of_nonneg (q50 ht)]
  exact (q51 t).le
lemma q42:Measurable q6 :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
private lemma q207 (t : ℝ) :
    q7.q5 (fun _ : ℕ => (1 : ℂ)) t=(⌊t⌋₊ : ℂ):=by
  unfold q7.q5
  simp
private lemma q304 :
    IsPreconnected ({s : ℂ | 0< s.re} \ {(1 : ℂ)}):=by
  set U:Set ℂ := {s : ℂ | 0< s.re} \ {(1 : ℂ)}
  have h2U:(2 : ℂ)∈U:=by
    refine ⟨by norm_num,?_⟩
    intro h; have:=congrArg Complex.re h; norm_num at this
  have hseg:∀ a b : ℂ,a∈U→ b∈U →
      (∀ t∈Set.Icc (0 : ℝ) 1,(1-(t : ℂ))*a+(t : ℂ)*b∈U) →
      JoinedIn U a b:=by
    intro a b ha hb hmem
    refine ⟨{
      toFun:=fun t=>(1-((t : ℝ) : ℂ))*a+((t : ℝ) : ℂ)*b
      continuous_toFun:=by fun_prop
      source':=by simp
      target':=by simp
    },fun t=>hmem t t.2⟩
  have hjoin2:∀ z∈U,JoinedIn U z (2 : ℂ):=by
    intro z hz
    have hz_re:0< z.re:=hz.1
    have hz_ne:z≠1:=hz.2
    by_cases him:z.im=0
    · by_cases hgt:1< z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre:((1-(t : ℂ))*z+(t : ℂ)*2).re=(1-t)*z.re+2*t:=by
          simp [Complex.mul_re]; ring
        refine ⟨show 0< ((1-(t : ℂ))*z+(t : ℂ)*2).re by rw [hre]; nlinarith [ht.1,ht.2],?_⟩
        intro h1
        have h1':((1-(t : ℂ))*z+(t : ℂ)*2).re=1:=by
          rw [Set.mem_singleton_iff] at h1; rw [h1,Complex.one_re]
        rw [hre] at h1'
        have hnn:0≤ (1-t)*(z.re-1):=mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      ·
        have hlt:z.re< 1:=lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI:z+I∈U:=by
          refine ⟨by simpa using hz_re,?_⟩
          intro h1; have:=congrArg Complex.im h1; simp [him] at this
        have h2I:(2 : ℂ)+I∈U:=by
          refine ⟨by norm_num,?_⟩
          intro h1; have:=congrArg Complex.im h1; simp at this
        have h1:JoinedIn U z (z+I):=hseg z (z+I) hz hzI fun t ht=>by
          have hre:((1-(t : ℂ))*z+(t : ℂ)*(z+I)).re=z.re:=by
            simp [Complex.mul_re]; ring
          refine ⟨show 0< ((1-(t : ℂ))*z+(t : ℂ)*(z+I)).re by rw [hre]; exact hz_re,?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have:=congrArg Complex.re h1; rw [hre,Complex.one_re] at this; linarith
        have h2:JoinedIn U (z+I) (2+I):=hseg (z+I) (2+I) hzI h2I fun t ht=>by
          have hre:((1-(t : ℂ))*(z+I)+(t : ℂ)*(2+I)).re=(1-t)*z.re+2*t:=by
            simp [Complex.mul_re]; ring
          have him':((1-(t : ℂ))*(z+I)+(t : ℂ)*(2+I)).im=1:=by
            simp [Complex.mul_im,him]
          refine ⟨show 0< ((1-(t : ℂ))*(z+I)+(t : ℂ)*(2+I)).re by
            rw [hre]; nlinarith [ht.1,ht.2],?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have:=congrArg Complex.im h1; rw [him',Complex.one_im] at this; norm_num at this
        have h3:JoinedIn U (2+I) 2:=hseg (2+I) 2 h2I h2U fun t ht=>by
          have hre:((1-(t : ℂ))*(2+I)+(t : ℂ)*2).re=2:=by
            simp [Complex.mul_re]; ring
          refine ⟨show 0< ((1-(t : ℂ))*(2+I)+(t : ℂ)*2).re by rw [hre]; norm_num,?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have:=congrArg Complex.re h1; rw [hre,Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    ·
      set w : ℂ := (2 : ℂ)+I*(z.im : ℂ)
      have hw:w∈U:=by
        refine ⟨by simp [w],?_⟩
        intro h1; have:=congrArg Complex.re h1; simp [w] at this
      have h1:JoinedIn U z w:=hseg z w hz hw fun t ht=>by
        have hre:((1-(t : ℂ))*z+(t : ℂ)*w).re=(1-t)*z.re+2*t:=by
          simp [w,Complex.mul_re]; ring
        have him':((1-(t : ℂ))*z+(t : ℂ)*w).im=z.im:=by
          simp [w,Complex.mul_im]; ring
        refine ⟨show 0< ((1-(t : ℂ))*z+(t : ℂ)*w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0<;>nlinarith [ht.1,ht.2],?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have:=congrArg Complex.im h1; rw [him',Complex.one_im] at this; exact him this
      have h2:JoinedIn U w 2:=hseg w 2 hw h2U fun t ht=>by
        have hre:((1-(t : ℂ))*w+(t : ℂ)*2).re=2:=by
          simp [w,Complex.mul_re]; ring
        refine ⟨show 0< ((1-(t : ℂ))*w+(t : ℂ)*2).re by rw [hre]; norm_num,?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have:=congrArg Complex.re h1; rw [hre,Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc:IsPathConnected U:=⟨2,h2U,fun z hz=>(hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected
theorem q78 {s : ℂ} (hs:0< s.re) (hs1:s≠1) :
    riemannZeta s-1/(s-1) =
      1-s * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1):=by
  set U:Set ℂ := {z : ℂ | 0< z.re} \ {(1 : ℂ)}
  have hU_open:IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an:AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z-1/(z-1)) U:=by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1:z≠1:=hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas:Measurable (fun t : ℝ => -((q6 t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp q42).neg
  have hE_bd:∀ t : ℝ,1≤ t → ‖-((q6 t : ℝ) : ℂ)‖ ≤ 1*t^(0 : ℝ):=by
    intro t ht
    rw [norm_neg,Real.rpow_zero,mul_one]
    exact q82 (zero_le_one.trans ht)
  have hRHS_an:AnalyticOnNhd ℂ
      (fun z : ℂ => 1-z * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)) U:=by
    have h1:=q7.q173 hE_meas zero_le_one hE_bd
    have hEq:(fun z : ℂ => 1+z * ∫ t in Ioi (1 : ℝ),(-((q6 t : ℝ) : ℂ))*(t : ℂ)^(-z-1)) =
        fun z : ℂ => 1-z * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1):=by
      funext z
      have hneg:(fun t : ℝ => (-((q6 t : ℝ) : ℂ))*(t : ℂ)^(-z-1)) =
          fun t : ℝ => -(((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)):=by funext t; ring
      rw [hneg,integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz=>hz.1)
  have hEq_gt1:∀ z : ℂ,1< z.re →
      riemannZeta z-1/(z-1) =
        1-z * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1):=by
    intro z hz
    have hL_eq:LSeries (fun _ : ℕ => (1 : ℂ)) z=riemannZeta z:=by
      have h1:=ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum:LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z:=by
      have h1:=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term,hn,ArithmeticFunction.zeta_apply]
    have hbd_step:∀ t : ℝ,1≤ t → ‖q7.q5 (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1*t:=by
      intro t ht
      rw [q207,one_mul,Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel:=q7.q300 hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt:(fun t : ℝ => (q7.q5 (fun _ : ℕ => (1 : ℂ)) t-(t : ℂ)) *
          (t : ℂ)^(-z-1)) =
        fun t : ℝ => -(((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)):=by
      funext t
      rw [q207]
      unfold q6
      push_cast
      ring
    rw [hpt,integral_neg]
    ring
  have hEv:(fun z : ℂ => riemannZeta z-1/(z-1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1-z * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)):=by
    have hopen1:IsOpen {z : ℂ | 1< z.re}:=isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num:(1 : ℝ)< (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U:(2 : ℂ)∈U:=⟨by norm_num,fun h=>by
    have:=congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an q304
    h2U hEv ⟨hs,hs1⟩
lemma q322 {a : ℝ} (ha:1≤ a) {s : ℂ} (hs:0< s.re) :
    ‖∫ t in Ioi a,((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ ≤ a^(-s.re)/s.re:=by
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hre : -s.re-1 < -1:=by linarith
  have hint_dom:IntegrableOn (fun t : ℝ => t^(-s.re-1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a,t^(-s.re-1)=a^(-s.re)/s.re:=by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re-1+1 = -s.re:=by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a,((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖
      ≤ ∫ t in Ioi a,‖((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a,t^(-s.re-1):=by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full:IntegrableOn (fun t : ℝ => ((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)) (Ioi (1 : ℝ)) :=
            q7.q66
              (Complex.measurable_ofReal.comp q42)
              (fun u hu=>by simpa [Real.rpow_zero] using q82 (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0:0< t:=ha0.trans ht
          rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre':(-s-1).re = -s.re-1:=by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q82 ht0.le)
    _ =a^(-s.re)/s.re:=hint_val
theorem q190 {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im=0 ∧
    1/(σ - 1)≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1):=by
  have hs0:0< (σ : ℂ).re:=by simp; linarith
  have hs1:(σ : ℂ)≠1:=by
    intro h; have:=congrArg Complex.re h; simp at this; linarith
  have hem:=q78 hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1) =
      (((∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1) : ℝ) : ℂ)):=by
    have hpt:EqOn (fun t : ℝ => ((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1))
        (fun t : ℝ => (((q6 t*t^(-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)):=by
      intro t ht
      have ht0:0< t:=zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ)-1=(((-σ - 1 : ℝ) : ℂ)):=by push_cast; ring
      rw [hexp,← Complex.ofReal_cpow ht0.le,Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1:=by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((q42.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0:0< t:=zero_lt_one.trans ht
      change ‖q6 t*t^(-σ - 1)‖ ≤ t^(-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (q50 ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le)
  have hzeta_real:riemannZeta (σ : ℂ) =
      (((1/(σ - 1)+1 - σ * ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1) : ℝ) : ℂ)):=by
    have h1:riemannZeta (σ : ℂ) =
        1/((σ : ℂ)-1)+1-(σ : ℂ) * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1):=by
      linear_combination hem
    rw [h1,hreal_int]
    push_cast; rfl
  have hint_nn:0 ≤ ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1):=by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    exact mul_nonneg (q50 ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1)≤ 1 / σ := by
    have hre : -σ - 1 < -1:=by linarith
    have hint_dom:IntegrableOn (fun t : ℝ => t^(-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f:IntegrableOn (fun t : ℝ => q6 t*t^(-σ - 1)) (Ioi (1 : ℝ)):=by
      refine hint_dom.mono' ((q42.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0:0< t:=zero_lt_one.trans ht
      change ‖q6 t*t^(-σ - 1)‖ ≤ t^(-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (q50 ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le
    have hval : ∫ t in Ioi (1 : ℝ),t^(-σ - 1)=1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one,Real.one_rpow]
      have h1 : -σ - 1+1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le
  rw [hzeta_real,Complex.ofReal_im,Complex.ofReal_re]
  have hσ_pos:0 < σ := by linarith
  have hσ1_ne : σ - 1≠0:=by linarith
  have hupper:1/(σ - 1)+1 = σ / (σ - 1):=by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1)≤ 1:=by
    have h1:=mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl,?_,?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]
private lemma q176 {f : ℕ → ℂ} (hf:∀ n,‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ)+I*(t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re:=by
  have hs:1< ((σ : ℂ)+I*(t : ℂ)).re:=by simp [hσ]
  have hsσ : 1< (σ : ℂ).re:=by simp [hσ]
  have hsum_z:Summable (fun n : ℕ => if n=0 then (0 : ℝ) else (n : ℝ)^(-σ)):=by
    have h1:=(ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn,ArithmeticFunction.zeta_apply,if_neg hn,Nat.cast_one,
        norm_div,norm_one,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re,if_neg hn,one_div,Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f:Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ)+I*(t : ℂ)) n‖):=by
    refine Summable.of_nonneg_of_le (fun _ =>norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn,norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ)+I*(t : ℂ)).re = σ by simp,if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re:(riemannZeta (σ : ℂ)).re = ∑' n : ℕ,if n=0 then (0 : ℝ) else (n : ℝ)^(-σ):=by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ:=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply,Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0:(0 : ℝ)< (n : ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term,hn,↓reduceIte,ArithmeticFunction.zeta_apply,Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow:((n : ℂ)^(σ : ℂ))=(((n : ℝ) ^ σ : ℝ) : ℂ):=by
        rw [← Complex.ofReal_natCast,Complex.ofReal_cpow hn0.le]
      rw [hcpow,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re,one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn,norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ)+I*(t : ℂ)).re = σ by simp,if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
private lemma q365 (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1:=by
  by_cases h:Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow,norm_neg,norm_one,one_pow]
  · simp [ArithmeticFunction.moebius,h]
set_option maxHeartbeats 2000000 in
theorem q191 {σ : ℝ} (hσ : 1 < σ) :
    (q41.q84 (σ : ℂ)).re≤ 1/(σ - 1)+1:=by
  have hs0:0< (σ : ℂ).re:=by simp; linarith
  have hs1:(σ : ℂ)≠1:=by
    intro h; have:=congrArg Complex.re h; simp at this; linarith
  have hE_meas:Measurable (fun t : ℝ => ((q6 t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp q42
  have hE_bd:∀ t : ℝ,1≤ t → ‖((q6 t : ℝ) : ℂ)‖ ≤ 1*t^(0 : ℝ):=by
    intro t ht; simpa [Real.rpow_zero] using q82 (zero_le_one.trans ht)
  have hI_d:=q7.q95 hE_meas zero_le_one hE_bd hs0
  have hEq:riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1/(z-1)+1-z * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1):=by
    have hopen:IsOpen ({z : ℂ | 0< z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0,hs1⟩] with z hz
    linear_combination q78 hz.1 hz.2
  have hpole_d:HasDerivAt (fun z : ℂ => 1/(z-1)) (-1/((σ : ℂ)-1)^2) (σ : ℂ):=by
    have h1:=((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z=>by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d:deriv riemannZeta (σ : ℂ) =
      -1/((σ : ℂ)-1)^2 -
        (∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1)) -
        (σ : ℂ)*(∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ) *
          (-(Real.log t : ℂ)*(t : ℂ)^(-(σ : ℂ)-1))):=by
    rw [hEq.deriv_eq]
    have h1:=(hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  have hint_real1:IntegrableOn (fun t : ℝ => q6 t*t^(-σ - 1)) (Ioi (1 : ℝ)):=by
    have hre : -σ - 1 < -1:=by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((q42.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (q50 ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le
  have hreal1:(∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1)).re =
      ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1):=by
    have hpt:EqOn (fun t : ℝ => ((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1))
        (fun t : ℝ => (((q6 t*t^(-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)):=by
      intro t ht
      have ht0:0< t:=zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ)-1=(((-σ - 1 : ℝ) : ℂ)):=by push_cast; ring
      rw [hexp,← Complex.ofReal_cpow ht0.le,Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm:=Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2:IntegrableOn (fun t : ℝ => -(q6 t*Real.log t*t^(-σ - 1))) (Ioi (1 : ℝ)):=by
    set e : ℝ := (σ - 1)/2
    have he0:0< e:=by dsimp only [e]; linarith
    have hre:e - σ - 1 < -1:=by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((q42.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1:1< t:=ht
    have ht0:0< t:=zero_lt_one.trans ht1
    rw [norm_neg,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (q50 ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog:Real.log t≤ e⁻¹ * t^e:=by
      have:=Real.log_le_rpow_div ht0.le he0
      linarith [show t^e/e=e⁻¹ * t^e by ring]
    have hcomb:t^e*t^(-σ - 1)=t^(e - σ - 1):=by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1:q6 t*Real.log t≤ 1*(e⁻¹ * t^e) :=
      mul_le_mul (q51 t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc q6 t*Real.log t*t^(-σ - 1)
        ≤ (1*(e⁻¹ * t^e))*t^(-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ =e⁻¹ * (t^e*t^(-σ - 1)):=by ring
      _ =e⁻¹ * t^(e - σ - 1):=by rw [hcomb]
  have hreal2:(∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ) *
        (-(Real.log t : ℂ)*(t : ℂ)^(-(σ : ℂ)-1))).re =
      -(∫ t in Ioi (1 : ℝ),q6 t*Real.log t*t^(-σ - 1)):=by
    have hpt:EqOn (fun t : ℝ => ((q6 t : ℝ) : ℂ) *
          (-(Real.log t : ℂ)*(t : ℂ)^(-(σ : ℂ)-1)))
        (fun t : ℝ => (((-(q6 t*Real.log t*t^(-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)):=by
      intro t ht
      have ht0:0< t:=zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ)-1=(((-σ - 1 : ℝ) : ℂ)):=by push_cast; ring
      rw [hexp,← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm:=Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply,integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re:(-deriv riemannZeta (σ : ℂ)).re≤ 1/(σ - 1)^2+1 / σ := by
    have h1:(-deriv riemannZeta (σ : ℂ)).re =
        1/(σ - 1)^2 +
          (∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ),q6 t*Real.log t*t^(-σ - 1)):=by
      rw [hzeta_d]
      have hp:(1/((σ : ℂ)-1)^2).re=1/(σ - 1)^2:=by
        have hcast:((σ : ℂ)-1)^2=((((σ - 1)^2 : ℝ) : ℂ)):=by push_cast; ring
        rw [hcast,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
      simp only [neg_sub,Complex.sub_re,Complex.re_ofReal_mul,hreal1,hreal2]
      have hp':(-1/((σ : ℂ)-1)^2).re = -(1/(σ - 1)^2):=by
        rw [neg_div,Complex.neg_re,hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1)≤ 1 / σ := by
      have hre : -σ - 1 < -1:=by linarith
      have hint_dom:IntegrableOn (fun t : ℝ => t^(-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f:IntegrableOn (fun t : ℝ => q6 t*t^(-σ - 1)) (Ioi (1 : ℝ)):=by
        refine hint_dom.mono' ((q42.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0:0< t:=zero_lt_one.trans ht
        change ‖q6 t*t^(-σ - 1)‖ ≤ t^(-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (q50 ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le
      have hval : ∫ t in Ioi (1 : ℝ),t^(-σ - 1)=1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one,Real.one_rpow]
        have h2 : -σ - 1+1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0:0< t:=zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (q51 t).le
    have hint2_nn:0 ≤ ∫ t in Ioi (1 : ℝ),q6 t*Real.log t*t^(-σ - 1):=by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1:1< t:=ht
      have ht0:0< t:=zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (q50 ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  obtain ⟨hz_im,hz_ge,_⟩ := q190 hσ
  have hz_pos:0< (riemannZeta (σ : ℂ)).re:=lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq:riemannZeta (σ : ℂ)=(((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold q41.q84
  rw [hz_eq,Complex.div_ofReal_re]
  have hσ1_pos:0 < σ - 1:=by linarith
  have hσ_pos:0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re/(riemannZeta (σ : ℂ)).re
      ≤ (1/(σ - 1)^2+1 / σ)/(1/(σ - 1)):=by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ =1/(σ - 1)+(σ - 1) / σ := by
        field_simp [hσ1_pos.ne',hσ_pos.ne']
    _ ≤ 1/(σ - 1)+1:=by
        have hfrac:(σ - 1) / σ ≤ 1:=(div_le_one hσ_pos).mpr (by linarith)
        linarith
theorem q167 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ σ / (σ - 1) ∧
    ‖1/DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ σ / (σ - 1) ∧
    ‖q41.q39 χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ 1/(σ - 1)+1:=by
  have hs:1< ((σ : ℂ)+I*(t : ℂ)).re:=by simp [hσ]
  have hsσ : 1< (σ : ℂ).re:=by simp [hσ]
  have hζ_le:=(q190 hσ).2.2
  have h1 : ‖DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ σ / (σ - 1):=by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact (q176 (fun n => χ.norm_le_one _) hσ t).trans hζ_le
  have h2 : ‖1/DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ σ / (σ - 1):=by
    have hmul:=DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
    have hne:DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ))≠0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr (by
        intro h; have:=congrArg Complex.re h; simp at this; linarith)) hs.le
    have hinv:1/DirichletCharacter.LFunction χ ((σ : ℂ)+I*(t : ℂ)) =
        LSeries ((fun n : ℕ => χ (n:ZMod q))*fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
          ((σ : ℂ)+I*(t : ℂ)):=by
      rw [div_eq_iff hne,mul_comm,hmul]
    rw [hinv]
    refine (q176 (fun n => ?_) hσ t).trans hζ_le
    dsimp [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (q365 n)
  have h3 : ‖q41.q39 χ ((σ : ℂ)+I*(t : ℂ))‖ ≤ 1/(σ - 1)+1:=by
    refine le_trans ?_ (q191 hσ)
    rw [q41.q100 χ hs,
      q41.q183 hsσ]
    have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
    have hsumt := χ.LSeriesSummable_twist_vonMangoldt hs
    unfold LSeries
    rw [← Complex.reCLM_apply,Complex.reCLM.map_tsum hsumσ]
    refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
    refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0:(0 : ℝ)< (n : ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,Complex.reCLM_apply,
        norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ)+I*(t : ℂ)).re = σ by simp]
      have hcpow:((n : ℂ)^(σ : ℂ))=(((n : ℝ) ^ σ : ℝ) : ℂ):=by
        rw [← Complex.ofReal_natCast,Complex.ofReal_cpow hn0.le]
      rw [hcpow,← Complex.ofReal_div,Complex.ofReal_re]
      gcongr
      dsimp [Pi.mul_apply]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  exact ⟨h1,h2,h3⟩
theorem q121 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖q7.q5 (fun n => χ (n:ZMod q)) t‖ ≤ (q : ℝ):=by
  unfold q7.q5
  have hq0:0< q:=NeZero.pos q
  have hblock:∀ k : ℕ,∑ n∈Finset.Icc 1 (k*q),χ (n:ZMod q)=0:=by
    intro k
    induction k with
    | zero=>simp
    | succ m ih =>
      have hmq:(m+1)*q=m*q+q:=by ring
      have hsplit:Finset.Icc 1 ((m+1)*q) =
          Finset.Icc 1 (m*q)∪Finset.Icc (m*q+1) ((m+1)*q):=by
        ext n; simp only [Finset.mem_Icc,Finset.mem_union]; omega
      have hdisj:Disjoint (Finset.Icc 1 (m*q)) (Finset.Icc (m*q+1) ((m+1)*q)):=by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2; omega
      rw [hsplit,Finset.sum_union hdisj,ih,zero_add]
      have hfull : ∑ n∈Finset.Icc (m*q+1) ((m+1)*q),χ (n:ZMod q) =
          ∑ a:ZMod q,χ a:=by
        refine Finset.sum_bij (fun n _ =>(n:ZMod q)) (fun _ _ =>Finset.mem_univ _) ?_ ?_ ?_
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_Icc] at hn₁ hn₂
          have hdvd:(q : ℤ)∣((n₁ : ℤ)-(n₂ : ℤ)):=by
            have h0:(((n₁ : ℤ)-(n₂ : ℤ) : ℤ):ZMod q)=0:=by
              push_cast; exact sub_eq_zero.mpr heq
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
          obtain ⟨c,hc⟩ := hdvd
          have hlt1:(n₁ : ℤ)-(n₂ : ℤ)< (q : ℤ):=by omega
          have hgt1 : -(q : ℤ)< (n₁ : ℤ)-(n₂ : ℤ):=by omega
          have hc0:c=0:=by nlinarith
          have hsub0:(n₁ : ℤ)-(n₂ : ℤ)=0:=by rw [hc,hc0,mul_zero]
          omega
        · intro a _
          set r : ℕ := a.val with hr_def
          have hr:r< q:=a.val_lt
          by_cases hr0:r=0
          · refine ⟨(m+1)*q,?_,?_⟩
            · simp only [Finset.mem_Icc]; omega
            · have ha0:a=0:=by
                have:=ZMod.natCast_zmod_val a
                rw [← this,← hr_def,hr0,Nat.cast_zero]
              rw [ha0]; push_cast; simp
          · refine ⟨m*q+r,?_,?_⟩
            · simp only [Finset.mem_Icc]; omega
            · push_cast; simp [hr_def]
        · intro _ _; rfl
      rw [hfull]
      exact MulChar.sum_eq_zero_of_ne_one hχ
  set N : ℕ := ⌊t⌋₊
  set k : ℕ := N/q
  set r : ℕ := N%q
  have hdiv:N=k*q+r:=by
    rw [mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr_lt:r< q:=Nat.mod_lt N hq0
  have hsplit:Finset.Icc 1 N=Finset.Icc 1 (k*q)∪Finset.Icc (k*q+1) N:=by
    ext n; simp only [Finset.mem_Icc,Finset.mem_union]; omega
  have hdisj:Disjoint (Finset.Icc 1 (k*q)) (Finset.Icc (k*q+1) N):=by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2; omega
  rw [hsplit,Finset.sum_union hdisj,hblock k,zero_add]
  calc ‖∑ n∈Finset.Icc (k*q+1) N,χ (n:ZMod q)‖
      ≤ ∑ n∈Finset.Icc (k*q+1) N,‖χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Icc (k*q+1) N,(1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
    _ =((Finset.Icc (k*q+1) N).card : ℝ):=by simp
    _ ≤ (q : ℝ):=by
        rw [Nat.card_Icc]
        have hle:N+1-(k*q+1)≤ q:=by omega
        exact_mod_cast hle
theorem q314 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs:0< s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1):=by
  have hopen:IsOpen {z : ℂ | 0< z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have hpc:IsPreconnected {z : ℂ | 0< z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hLHS_an:AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0< z.re}:=by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) hopen
    exact (DirichletCharacter.differentiableAt_LFunction χ z (.inr hχ)).differentiableWithinAt
  have hE_meas:Measurable (q7.q5 (fun n => χ (n:ZMod q))) :=
    q7.q69 _
  have hE_bd:∀ t : ℝ,1≤ t →
      ‖q7.q5 (fun n => χ (n:ZMod q)) t‖ ≤ (q : ℝ)*t^(0 : ℝ):=by
    intro t _; simpa [Real.rpow_zero] using q121 hχ t
  have hRHS_an:AnalyticOnNhd ℂ
      (fun z : ℂ => z * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-z-1))
      {z : ℂ | 0< z.re}:=by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
    have hd:=q7.q95 hE_meas (Nat.cast_nonneg q)
      hE_bd hz
    exact (differentiableAt_id.mul hd.differentiableAt).differentiableWithinAt
  have hEv:DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => z * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-z-1)):=by
    have hopen1:IsOpen {z : ℂ | 1< z.re}:=isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num:(1 : ℝ)< (2 : ℂ).re)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsum:LSeriesSummable (fun n => χ (n:ZMod q)) z:=by
      have h1:=ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine (h1.norm).of_norm_bounded fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp only [LSeries.term,hn,↓reduceIte,ArithmeticFunction.zeta_apply,Nat.cast_one,
          norm_div,norm_one]
        gcongr
        exact χ.norm_le_one _
    exact q7.q120 hE_bd (by linarith) hsum
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hpc (by norm_num:(0 : ℝ)< (2 : ℂ).re)
    hEv hs
theorem norm_LFunction_le_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs:0< s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re:=by
  rw [q314 hχ hs,norm_mul]
  have hre : -s.re-1 < -1:=by linarith
  have hint_dom:IntegrableOn (fun t : ℝ => (q : ℝ)*t^(-s.re-1)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul (q : ℝ)
  have hint_val : ∫ t in Ioi (1 : ℝ),(q : ℝ)*t^(-s.re-1)=(q : ℝ)/s.re:=by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hre zero_lt_one,Real.one_rpow]
    have h1 : -s.re-1+1 = -s.re:=by ring
    rw [h1]; field_simp [hs.ne']
  have hint_f:IntegrableOn (fun t : ℝ =>
      q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)) (Ioi (1 : ℝ)) :=
    q7.q66
      (q7.q69 _)
      (fun t _ =>by simpa [Real.rpow_zero] using q121 hχ t) hs
  have hint_le : ‖∫ t in Ioi (1 : ℝ),
      q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ ≤
      (q : ℝ)/s.re:=by
    rw [← hint_val]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_f.norm hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre':(-s-1).re = -s.re-1:=by simp
    rw [hre']
    exact mul_le_mul_of_nonneg_right (q121 hχ t) (Real.rpow_nonneg ht0.le _)
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖
      ≤ ‖s‖ * ((q : ℝ)/s.re):=mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
    _ =(q : ℝ) * ‖s‖ / s.re:=by ring
theorem q68 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hlo:1/2≤ s.re) (hhi:s.re≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 2*(q : ℝ)*(|s.im| + 2):=by
  have hs0:0< s.re:=by linarith
  have hbd:=norm_LFunction_le_of_re_pos hχ hs0
  have hnorm_s : ‖s‖ ≤ |s.im| + 2:=by
    have h1:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have hq0:(0 : ℝ)≤ (q : ℝ):=Nat.cast_nonneg q
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ (q : ℝ) * ‖s‖ / s.re:=hbd
    _ ≤ (q : ℝ)*(|s.im| + 2)/(1/2):=by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_s hq0) (by positivity) hlo
    _ =2*(q : ℝ)*(|s.im| + 2):=by ring
end q14.q35
end
noncomputable section
open Complex DirichletCharacter Finset MeasureTheory Set Filter Topology
open scoped BigOperators ArithmeticFunction.vonMangoldt
namespace q14.q99
theorem q323 {m : ℕ} (hm:1≤ m) :
    ∑ k∈Finset.Icc 1 m,((k : ℝ))⁻¹ ≤ Real.log (m : ℝ)+1:=by
  induction m,hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc:Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k):=by
      ext n; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have hnot:k+1∉Finset.Icc 1 k:=by simp
    rw [hIcc,Finset.sum_insert hnot]
    have hk_pos:(0 : ℝ)< (k : ℝ):=Nat.cast_pos.mpr hk
    have hk1_pos:(0 : ℝ)< ((k+1 : ℕ) : ℝ):=by positivity
    have hstep:(((k+1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k+1 : ℕ) : ℝ)-Real.log (k : ℝ):=by
      have hexp:=Real.add_one_le_exp (-(((k+1 : ℕ) : ℝ))⁻¹)
      have hdiv:(k : ℝ)/((k+1 : ℕ) : ℝ) = -(((k+1 : ℕ) : ℝ))⁻¹ + 1:=by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      rw [← hdiv] at hexp
      have hlog:=Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_div hk_pos.ne' hk1_pos.ne',Real.log_exp] at hlog
      linarith
    linarith
theorem q97 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1):2≤ q:=by
  have hq0:q≠0:=NeZero.ne q
  by_contra hlt
  have hq1:q=1:=by omega
  subst hq1
  exact hχ (DirichletCharacter.level_one χ)
theorem q308 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ a:ZMod q,χ a=0:=by
  have hex:∃ u:(ZMod q)ˣ,χ (u:ZMod q)≠1:=by
    by_contra hall
    push Not at hall
    apply hχ
    ext a
    rw [hall a,MulChar.one_apply a.isUnit]
  obtain ⟨u,hu⟩ := hex
  set S : ℂ := ∑ a:ZMod q,χ a
  have hshift : χ (u:ZMod q)*S=S:=by
    dsimp only [S]
    rw [Finset.mul_sum]
    calc ∑ a:ZMod q,χ (u:ZMod q) * χ a
        = ∑ a:ZMod q,χ ((u:ZMod q)*a):=by
          refine Finset.sum_congr rfl fun a _ =>(map_mul χ _ _).symm
      _ = ∑ a:ZMod q,χ a :=
          Fintype.sum_equiv (MulAction.toPerm u) _ _ fun _ =>rfl
  have hmul:(χ (u:ZMod q)-1)*S=0:=by linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hu)
theorem q319 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M : ℕ) :
    ∑ n∈Finset.Ico M (M+q),χ (n:ZMod q)=0:=by
  have hbij :
      ∑ n∈Finset.Ico M (M+q),χ (n:ZMod q) = ∑ a:ZMod q,χ a:=by
    have hshift :
        ∑ n∈Finset.Ico M (M+q),χ (n:ZMod q) =
          ∑ k∈Finset.range q,χ ((M+k : ℕ):ZMod q):=by
      refine Finset.sum_bij (fun n _ =>n-M) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨M+k,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro n hn; simp only [Finset.mem_Ico] at hn; congr 2; omega
    rw [hshift]
    have hrange :
        ∑ k∈Finset.range q,χ ((M+k : ℕ):ZMod q) =
          ∑ a:ZMod q,χ ((M:ZMod q)+a):=by
      refine Finset.sum_bij (fun k _ =>(k:ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_range] at hk₁ hk₂
        have hv:=congrArg ZMod.val h
        rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hk₁,Nat.mod_eq_of_lt hk₂] at hv
        exact hv
      · intro a _
        exact ⟨a.val,Finset.mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
      · intro k _; simp [Nat.cast_add]
    rw [hrange]
    exact Fintype.sum_equiv (Equiv.addLeft (M:ZMod q)) _ _ fun _ =>rfl
  rw [hbij,q308 hχ]
theorem q282 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n∈Finset.Ico M (M+N),χ (n:ZMod q)‖ ≤ (q : ℝ):=by
  have hq_pos:0< q:=NeZero.pos q
  have hperiod_mul:∀ m : ℕ,∑ n∈Finset.Ico M (M+q*m),χ (n:ZMod q)=0:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
      have hqm:q*(m+1)=q*m+q:=by ring
      have hsplit:Finset.Ico M (M+q*(m+1)) =
          Finset.Ico M (M+q*m)∪Finset.Ico (M+q*m) (M+q*m+q):=by
        ext n; simp only [Finset.mem_Ico,Finset.mem_union]; omega
      have hdisj:Disjoint (Finset.Ico M (M+q*m)) (Finset.Ico (M+q*m) (M+q*m+q)):=by
        rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit,Finset.sum_union hdisj,ih,q319 hχ (M+q*m),add_zero]
  set m:=N/q
  set r:=N%q
  have hN:N=q*m+r:=(Nat.div_add_mod N q).symm
  have hr:r< q:=Nat.mod_lt N hq_pos
  have hsplit:Finset.Ico M (M+N) =
      Finset.Ico M (M+q*m)∪Finset.Ico (M+q*m) (M+N):=by
    ext n; simp only [Finset.mem_Ico,Finset.mem_union]; omega
  have hdisj:Disjoint (Finset.Ico M (M+q*m)) (Finset.Ico (M+q*m) (M+N)):=by
    rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit,Finset.sum_union hdisj,hperiod_mul m,zero_add]
  calc ‖∑ n∈Finset.Ico (M+q*m) (M+N),χ (n:ZMod q)‖
      ≤ ∑ n∈Finset.Ico (M+q*m) (M+N),‖χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ico (M+q*m) (M+N),(1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
    _ =((Finset.Ico (M+q*m) (M+N)).card : ℝ):=by simp
    _ =(r : ℝ):=by
        rw [Nat.card_Ico]
        exact_mod_cast (by omega:M+N-(M+q*m)=r)
    _ ≤ (q : ℝ):=by exact_mod_cast hr.le
theorem q65 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (x : ℝ) :
    ‖q7.q5 (fun n => χ (n:ZMod q)) x‖ ≤ (q : ℝ):=by
  unfold q7.q5
  have hIcc:Finset.Icc 1 ⌊x⌋₊ = Finset.Ico 1 (1 + ⌊x⌋₊):=by
    ext n; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
  rw [hIcc]
  exact q282 hχ 1 ⌊x⌋₊
theorem q174 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs:0< s.re) :
    LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1):=by
  set U:Set ℂ := {z : ℂ | 0< z.re}
  have hU_open:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hU_conv:Convex ℝ U:=by
    intro x hx y hy a b ha hb hab
    show 0< (a • x+b • y).re
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1:b=1:=by linarith
      subst hb1
      have hy0:0< y.re:=hy
      simpa using hy0
    · have hx0:0< x.re:=hx
      have hy0:0< y.re:=hy
      have h1:0< a*x.re:=mul_pos ha_pos hx0
      have h2:0≤ b*y.re:=mul_nonneg hb (le_of_lt hy0)
      linarith
  have hU_pre:IsPreconnected U:=hU_conv.isPreconnected
  have hbd:∀ t : ℝ,1≤ t →
      ‖q7.q5 (fun n => χ (n:ZMod q)) t‖ ≤ (q : ℝ)*t^(0 : ℝ):=by
    intro t _
    simpa using q65 hχ t
  have hLHS_an:AnalyticOnNhd ℂ (LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hRHS_an:AnalyticOnNhd ℂ
      (fun z : ℂ => z * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-z-1)) U:=by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hd:=q7.q95
      (q7.q69 (fun n => χ (n:ZMod q)))
      (Nat.cast_nonneg q) hbd hz
    exact (differentiableAt_id.mul hd.differentiableAt).differentiableWithinAt
  have h2U:(2 : ℂ)∈U:=by simp [U]
  have hEv:LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => z * ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-z-1)):=by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp:1< (2 : ℂ).re)] with z (hz:1< z.re)
    have hz0:0< z.re:=by linarith
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    exact q7.q120 hbd hz0
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz)
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_pre h2U hEv hs
private lemma q286 {f : ℝ → ℂ} {a : ℝ} (ha:1≤ a)
    (hint:IntegrableOn f (Ioi (1 : ℝ))) :
    ∫ t in Ioi (1 : ℝ),f t =
      (∫ t in (1 : ℝ)..a,f t) + ∫ t in Ioi a,f t:=by
  have hunion:Ioi (1 : ℝ)=Ioc (1 : ℝ) a∪Ioi a:=(Ioc_union_Ioi_eq_Ioi ha).symm
  have hdisj:Disjoint (Ioc (1 : ℝ) a) (Ioi a):=Ioc_disjoint_Ioi_same
  have hsub1:Ioc (1 : ℝ) a⊆Ioi (1 : ℝ):=Ioc_subset_Ioi_self
  have hsub2:Ioi a⊆Ioi (1 : ℝ):=Ioi_subset_Ioi ha
  rw [hunion,setIntegral_union hdisj measurableSet_Ioi (hint.mono_set hsub1) (hint.mono_set hsub2),
    intervalIntegral.integral_of_le ha]
theorem q177 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {N : ℕ} (hN:1≤ N) {s : ℂ} (hs:0< s.re) :
    LFunction χ s =
      (∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-s)) -
        q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-s) +
        s * ∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1):=by
  have hN1:(1 : ℝ)≤ (N : ℝ):=Nat.one_le_cast.mpr hN
  have hbd:∀ t : ℝ,1≤ t →
      ‖q7.q5 (fun n => χ (n:ZMod q)) t‖ ≤ (q : ℝ)*t^(0 : ℝ):=by
    intro t _
    simpa using q65 hχ t
  have hint:IntegrableOn
      (fun t : ℝ => q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1))
      (Ioi (1 : ℝ)) :=
    q7.q66
      (q7.q69 _) hbd hs
  rw [q174 hχ hs,q286 hN1 hint,
    mul_add]
  have hab:=q7.q186
    (fun n => χ (n:ZMod q)) hN1 s
  rw [Nat.floor_natCast] at hab
  linear_combination -hab
private lemma q416:(1.38 : ℝ)< Real.log 4:=by
  have h4:Real.log 4=2*Real.log 2:=by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]
private lemma q339 {q : ℕ} (hq:2≤ q) (t : ℝ) :
    (1.38 : ℝ)< Real.log ((q : ℝ)*(|t| + 2)):=by
  have h4le:(4 : ℝ)≤ (q : ℝ)*(|t| + 2):=by
    have hqR:(2 : ℝ)≤ (q : ℝ):=by exact_mod_cast hq
    have htR:(2 : ℝ) ≤ |t| + 2:=by linarith [abs_nonneg t]
    nlinarith
  exact lt_of_lt_of_le q416 (Real.log_le_log (by norm_num) h4le)
set_option maxHeartbeats 2000000 in
theorem q296 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs1:1≤ s.re) (hs2:s.re≤ 2) :
    ‖LFunction χ s‖ ≤ 5*Real.log ((q : ℝ)*(|s.im| + 2)):=by
  have hq2:2≤ q:=q97 hχ
  have hq_pos:(0 : ℝ)< (q : ℝ):=Nat.cast_pos.mpr (by omega)
  have hs0:0< s.re:=by linarith
  set L : ℝ := Real.log ((q : ℝ)*(|s.im| + 2))
  have hL:(1.38 : ℝ)< L:=q339 hq2 s.im
  set X : ℝ := (q : ℝ)*(|s.im| + 2)
  have hX4:(4 : ℝ)≤ X:=by
    have hqR:(2 : ℝ)≤ (q : ℝ):=by exact_mod_cast hq2
    nlinarith [abs_nonneg s.im]
  set N : ℕ := ⌊X⌋₊ + 1
  have hN1:1≤ N:=Nat.succ_le_succ (Nat.zero_le _)
  have hN_ge:X≤ (N : ℝ):=by
    dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one X).le
  have hN_le:(N : ℝ)≤ 2*X:=by
    dsimp only [N]; push_cast
    have hfl:(⌊X⌋₊ : ℝ)≤ X:=Nat.floor_le (by linarith)
    linarith
  have hN_pos:(0 : ℝ)< (N : ℝ):=Nat.cast_pos.mpr hN1
  rw [q177 hχ hN1 hs0]
  have hT1 : ‖∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-s)‖ ≤ Real.log (N : ℝ)+1:=by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n∈Finset.Icc 1 N,‖χ (n:ZMod q)*(n : ℂ)^(-s)‖
        ≤ ∑ n∈Finset.Icc 1 N,((n : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1
          have hn1R:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr hn1
          rw [norm_mul,Complex.norm_natCast_cpow_of_pos hn1,neg_re]
          calc ‖χ (n:ZMod q)‖ * (n : ℝ)^(-s.re)
              ≤ 1*(n : ℝ)^(-s.re) :=
                mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg (by positivity) _)
            _ =(n : ℝ)^(-s.re):=one_mul _
            _ ≤ (n : ℝ)^(-1 : ℝ):=Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
            _ =((n : ℝ))⁻¹ := Real.rpow_neg_one _
      _ ≤ Real.log (N : ℝ)+1:=q323 hN1
  have hT2 : ‖q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-s)‖ ≤ 1:=by
    rw [norm_mul,Complex.norm_natCast_cpow_of_pos hN1,neg_re]
    have hpow:(N : ℝ)^(-s.re)≤ ((N : ℝ))⁻¹ := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
    calc ‖q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)‖ * (N : ℝ)^(-s.re)
        ≤ (q : ℝ)*((N : ℝ))⁻¹ :=
          mul_le_mul (q65 hχ (N : ℝ)) hpow
            (Real.rpow_nonneg hN_pos.le _) hq_pos.le
      _ =(q : ℝ)/(N : ℝ):=by rw [div_eq_mul_inv]
      _ ≤ 1:=by
          rw [div_le_one hN_pos]
          have:(q : ℝ)≤ X:=by dsimp only [X]; nlinarith [abs_nonneg s.im]
          linarith
  have hT3 : ‖s * ∫ t in Ioi (N : ℝ),
      q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ ≤ 1:=by
    rw [norm_mul]
    have hdom:IntegrableOn (fun t : ℝ => (q : ℝ)*t^(-s.re-1)) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos).const_mul (q : ℝ)
    have hint_le :
        ‖∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ ≤
        (q : ℝ)*(N : ℝ)^(-s.re)/s.re:=by
      have h1 :
          ‖∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ ≤
          ∫ t in Ioi (N : ℝ),(q : ℝ)*t^(-s.re-1):=by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ =>norm_nonneg _) hdom ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0:0< t:=hN_pos.trans ht
        dsimp only
        rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre:(-s-1).re = -s.re-1:=by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (q65 hχ t)
          (Real.rpow_nonneg ht0.le _)
      have heval : ∫ t in Ioi (N : ℝ),(q : ℝ)*t^(-s.re-1)=(q : ℝ)*(N : ℝ)^(-s.re)/s.re:=by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hN_pos]
        have hden : -s.re-1+1 = -s.re:=by ring
        rw [hden]; field_simp [hs0.ne']
      exact h1.trans_eq heval
    have hns : ‖s‖ ≤ |s.im| + 2:=by
      have h:=Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs0] at h
      linarith
    have hpow:(N : ℝ)^(-s.re)≤ ((N : ℝ))⁻¹ := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
    calc ‖s‖ *
          ‖∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖
        ≤ (|s.im| + 2)*((q : ℝ)*(N : ℝ)^(-s.re)/s.re) :=
          mul_le_mul hns hint_le (norm_nonneg _) (by positivity)
      _ ≤ (|s.im| + 2)*((q : ℝ)*((N : ℝ))⁻¹ / 1):=by
          gcongr
      _ =X/(N : ℝ):=by dsimp only [X]; field_simp [hN_pos.ne']
      _ ≤ 1:=(div_le_one hN_pos).mpr hN_ge
  have hlogN:Real.log (N : ℝ)≤ L+Real.log 2:=by
    have h1:=Real.log_le_log hN_pos hN_le
    rw [Real.log_mul (by norm_num) (by linarith:X≠0)] at h1
    linarith
  have hlog2:Real.log 2< 1:=by linarith [Real.log_two_lt_d9]
  calc ‖(∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-s)) -
          q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-s) +
          s * ∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖
      ≤ ‖(∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-s)) -
            q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-s)‖ +
          ‖s * ∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ :=
        norm_add_le _ _
    _ ≤ (‖∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-s)‖ +
          ‖q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-s)‖) +
          ‖s * ∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-s-1)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.log (N : ℝ)+1+1)+1:=by linarith
    _ ≤ 5*L:=by linarith
end q14.q99
end
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators
namespace q14.q205
def q58 (z : ℂ) : ℂ :=
  1+(z-1) *
    (1-z * ∫ t in Ioi (1 : ℝ),
      ((q35.q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1))
theorem q417:q58 1=1:=by
  simp [q58]
theorem q328 {z : ℂ} (hz:0< z.re) (hz1:z≠1) :
    q58 z=(z-1)*riemannZeta z:=by
  unfold q58
  rw [← q35.q78 hz hz1]
  have hne:z-1≠0:=sub_ne_zero.mpr hz1
  field_simp [hne]
  ring
theorem q340:DifferentiableOn ℂ q58 {z : ℂ | 0< z.re}:=by
  have hE_meas:Measurable (fun t : ℝ => -((q35.q6 t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp q35.q42).neg
  have hE_bd:∀ t : ℝ,1≤ t →
      ‖-((q35.q6 t : ℝ) : ℂ)‖ ≤ 1*t^(0 : ℝ):=by
    intro t ht
    rw [norm_neg,Real.rpow_zero,mul_one]
    exact q35.q82 (zero_le_one.trans ht)
  have hH_an:=q7.q173 hE_meas zero_le_one hE_bd
  have hEq:(fun z : ℂ => 1+z * ∫ t in Ioi (1 : ℝ),
        (-((q35.q6 t : ℝ) : ℂ))*(t : ℂ)^(-z-1)) =
      fun z : ℂ => 1-z * ∫ t in Ioi (1 : ℝ),
        ((q35.q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1):=by
    funext z
    have hneg:(fun t : ℝ => (-((q35.q6 t : ℝ) : ℂ))*(t : ℂ)^(-z-1)) =
        fun t : ℝ => -(((q35.q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)):=by
      funext t; ring
    rw [hneg,integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff:DifferentiableOn ℂ
      (fun z : ℂ => 1-z * ∫ t in Ioi (1 : ℝ),
        ((q35.q6 t : ℝ) : ℂ)*(t : ℂ)^(-z-1)) {z : ℂ | 0< z.re} :=
    hH_an.differentiableOn
  unfold q58
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)
end q14.q205
end
noncomputable section
open Complex DirichletCharacter Finset MeasureTheory Set Filter Topology
open q14.q99
open scoped BigOperators
namespace q14.q98
theorem q287 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {N : ℕ} (hN:1≤ N) :
    ‖LFunction χ 1 - ∑ n∈Finset.Icc 1 N,χ (n:ZMod q)/(n : ℂ)‖ ≤
      2*(q : ℝ)/(N : ℝ):=by
  have hN_pos:(0 : ℝ)< (N : ℝ):=Nat.cast_pos.mpr hN
  have hs:(0 : ℝ)< (1 : ℂ).re:=by simp
  have hsplit:=q177 hχ hN hs
  have hsum_eq :
      ∑ n∈Finset.Icc 1 N,χ (n:ZMod q)*(n : ℂ)^(-(1 : ℂ)) =
        ∑ n∈Finset.Icc 1 N,χ (n:ZMod q)/(n : ℂ):=by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.cpow_neg_one,div_eq_mul_inv]
  rw [hsplit,hsum_eq]
  have hdiff :
      ((∑ n∈Finset.Icc 1 N,χ (n:ZMod q)/(n : ℂ)) -
        q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-(1 : ℂ)) +
        (1 : ℂ) * ∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t *
            (t : ℂ)^(-(1 : ℂ)-1)) -
        ∑ n∈Finset.Icc 1 N,χ (n:ZMod q)/(n : ℂ) =
      -(q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ)*(N : ℂ)^(-(1 : ℂ))) +
        ∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t *
            (t : ℂ)^(-(1 : ℂ)-1):=by
    ring
  rw [hdiff]
  have hT1 :
      ‖-(q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ) *
          (N : ℂ)^(-(1 : ℂ)))‖ ≤ (q : ℝ)/(N : ℝ):=by
    rw [norm_neg,norm_mul,Complex.cpow_neg_one,norm_inv,Complex.norm_natCast,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (q65 hχ (N : ℝ)) hN_pos.le
  have hT2 :
      ‖∫ t in Ioi (N : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t *
          (t : ℂ)^(-(1 : ℂ)-1)‖ ≤ (q : ℝ)/(N : ℝ):=by
    have hdom:IntegrableOn (fun t : ℝ => (q : ℝ)*t^(-2 : ℝ)) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hN_pos).const_mul (q : ℝ)
    have h1 :
        ‖∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t *
            (t : ℂ)^(-(1 : ℂ)-1)‖ ≤
        ∫ t in Ioi (N : ℝ),(q : ℝ)*t^(-2 : ℝ):=by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ =>norm_nonneg _) hdom ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0:0< t:=hN_pos.trans ht
      dsimp only
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre:(-(1 : ℂ)-1).re=(-2 : ℝ):=by norm_num
      rw [hre]
      exact mul_le_mul_of_nonneg_right (q65 hχ t)
        (Real.rpow_nonneg ht0.le _)
    have heval : ∫ t in Ioi (N : ℝ),(q : ℝ)*t^(-2 : ℝ)=(q : ℝ)/(N : ℝ):=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hN_pos]
      have hexp:(-2 : ℝ)+1 = -1:=by norm_num
      rw [hexp,Real.rpow_neg_one]
      field_simp [hN_pos.ne']
    exact h1.trans_eq heval
  calc ‖-(q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ) *
            (N : ℂ)^(-(1 : ℂ))) +
          ∫ t in Ioi (N : ℝ),
            q7.q5 (fun n => χ (n:ZMod q)) t *
              (t : ℂ)^(-(1 : ℂ)-1)‖
      ≤ ‖-(q7.q5 (fun n => χ (n:ZMod q)) (N : ℝ) *
            (N : ℂ)^(-(1 : ℂ)))‖ +
        ‖∫ t in Ioi (N : ℝ),
          q7.q5 (fun n => χ (n:ZMod q)) t *
            (t : ℂ)^(-(1 : ℂ)-1)‖ := norm_add_le _ _
    _ ≤ (q : ℝ)/(N : ℝ)+(q : ℝ)/(N : ℝ):=add_le_add hT1 hT2
    _ =2*(q : ℝ)/(N : ℝ):=by ring
theorem q302 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n∈Finset.Icc 1 N,χ (n:ZMod q)/(n : ℂ))
      atTop (nhds (LFunction χ 1)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero:Tendsto (fun N : ℕ => 2*(q : ℝ)/(N : ℝ)) atTop (nhds 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*(q : ℝ))
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_sub_rev]
  exact q287 hχ hN
theorem q123 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal:∀ a:ZMod q,(χ a).im=0) {σ : ℝ} (hσ : 0 < σ) :
    (LFunction χ (σ : ℂ)).im=0:=by
  have hs:0< (σ : ℂ).re:=by simpa using hσ
  rw [q174 hχ hs]
  have hstep_real:∀ t : ℝ,
      q7.q5 (fun n => χ (n:ZMod q)) t =
        ((∑ n∈Finset.Icc 1 ⌊t⌋₊,(χ (n:ZMod q)).re : ℝ) : ℂ):=by
    intro t
    unfold q7.q5
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact Complex.ext (by simp) (by simpa using hreal _)
  have hint_eq :
      ∫ t in Ioi (1 : ℝ),
        q7.q5 (fun n => χ (n:ZMod q)) t*(t : ℂ)^(-(σ : ℂ)-1) =
      ((∫ t in Ioi (1 : ℝ),
        (∑ n∈Finset.Icc 1 ⌊t⌋₊,(χ (n:ZMod q)).re)*t^(-σ - 1) : ℝ) : ℂ):=by
    have hof :
        ∫ t in Ioi (1 : ℝ),
          (((∑ n∈Finset.Icc 1 ⌊t⌋₊,(χ (n:ZMod q)).re)*t^(-σ - 1) : ℝ) : ℂ) =
        ((∫ t in Ioi (1 : ℝ),
          (∑ n∈Finset.Icc 1 ⌊t⌋₊,(χ (n:ZMod q)).re)*t^(-σ - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    rw [hstep_real t,Complex.ofReal_mul,show -(σ : ℂ)-1=((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht0.le]
  rw [hint_eq,← Complex.ofReal_mul,Complex.ofReal_im]
theorem q297 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hreal:∀ a:ZMod q,(χ a).im=0) {σ : ℝ} (hσ : 1 < σ) :
    0< (LFunction χ (σ : ℂ)).re:=by
  have hs:1< (σ : ℂ).re:=by simpa using hσ
  have heuler:=DirichletCharacter.LSeries_eulerProduct χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at heuler
  have hfin_pos:∀ N : ℕ,
      (∏ p∈N.primesBelow,(1 - χ (p:ZMod q)*(p : ℂ)^(-(σ : ℂ)))⁻¹).im=0 ∧
      0< (∏ p∈N.primesBelow,(1 - χ (p:ZMod q)*(p : ℂ)^(-(σ : ℂ)))⁻¹).re:=by
    intro N
    have hprod_real :
        ∏ p∈N.primesBelow,(1 - χ (p:ZMod q)*(p : ℂ)^(-(σ : ℂ)))⁻¹ =
          ((∏ p∈N.primesBelow,(1-(χ (p:ZMod q)).re*(p : ℝ)^(-σ))⁻¹ : ℝ) : ℂ):=by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos:(0 : ℝ)< (p : ℝ):=Nat.cast_pos.mpr (Nat.prime_of_mem_primesBelow hp).pos
      have hχp : χ (p:ZMod q)=((χ (p:ZMod q)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using hreal _)
      have hpow:(p : ℂ)^(-(σ : ℂ))=(((p : ℝ)^(-σ) : ℝ) : ℂ):=by
        rw [← Complex.ofReal_natCast,show -(σ : ℂ)=((-σ : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hp_pos.le]
      rw [hχp,hpow]
      push_cast; rfl
    rw [hprod_real,Complex.ofReal_im,Complex.ofReal_re]
    refine ⟨rfl,Finset.prod_pos fun p hp=>inv_pos.mpr ?_⟩
    have hp2:2≤ p:=(Nat.prime_of_mem_primesBelow hp).two_le
    have hp_pos:(0 : ℝ)< (p : ℝ):=by positivity
    have hp_gt1:(1 : ℝ)< (p : ℝ):=by exact_mod_cast (by omega:1< p)
    have hpow_lt1:(p : ℝ)^(-σ)< 1:=Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
    have hre_le1:(χ (p:ZMod q)).re≤ 1:=by
      have h1 : |(χ (p:ZMod q)).re| ≤ ‖χ (p:ZMod q)‖ := Complex.abs_re_le_norm _
      have h2 : ‖χ (p:ZMod q)‖ ≤ 1 := χ.norm_le_one _
      linarith [(le_abs_self _).trans (h1.trans h2)]
    have hmul_lt1:(χ (p:ZMod q)).re*(p : ℝ)^(-σ)< 1:=by
      have hpow_pos:0< (p : ℝ)^(-σ):=Real.rpow_pos_of_pos hp_pos _
      calc (χ (p:ZMod q)).re*(p : ℝ)^(-σ)
          ≤ 1*(p : ℝ)^(-σ):=mul_le_mul_of_nonneg_right hre_le1 hpow_pos.le
        _ =(p : ℝ)^(-σ):=one_mul _
        _ < 1:=hpow_lt1
    linarith
  have hre_ge:0≤ (LFunction χ (σ : ℂ)).re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp heuler)
      (Eventually.of_forall fun N=>(hfin_pos N).2.le)
  have him_zero:(LFunction χ (σ : ℂ)).im=0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp heuler)
      (tendsto_const_nhds.congr fun N=>(hfin_pos N).1.symm)
  have hne:LFunction χ (σ : ℂ)≠0 :=
    q142.q281 χ
      (Or.inr (by intro h1; have:=congrArg Complex.re h1; simp at this; linarith))
      (by simpa using hσ.le)
  have hre_ne:(LFunction χ (σ : ℂ)).re≠0:=fun h0 =>
    hne (Complex.ext (by simpa using h0) (by simpa using him_zero))
  exact lt_of_le_of_ne hre_ge hre_ne.symm
theorem q67 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hreal:∀ a:ZMod q,(χ a).im=0) :
    0< (DirichletCharacter.LFunction χ 1).re∧(DirichletCharacter.LFunction χ 1).im=0:=by
  have him:(DirichletCharacter.LFunction χ 1).im=0:=by
    simpa only [Complex.ofReal_one] using q123 hχ hreal zero_lt_one
  have hcont:Continuous (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hseq_tend:Tendsto (fun n : ℕ => (1 : ℝ)+((n+1 : ℕ) : ℝ)⁻¹) atTop (nhds 1):=by
    have hinv:Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hre_ge:0≤ (DirichletCharacter.LFunction χ 1).re:=by
    have ht:=(hcont.tendsto 1).comp hseq_tend
    simp only [Complex.ofReal_one] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have hgt:(1 : ℝ)< 1+((n+1 : ℕ) : ℝ)⁻¹ := by
      have:(0 : ℝ)< ((n+1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    exact (q297 hreal hgt).le
  have hne:DirichletCharacter.LFunction χ 1≠0 :=
    q142.q295 hχ
  have hre_ne:(DirichletCharacter.LFunction χ 1).re≠0:=fun h0 =>
    hne (Complex.ext (by simpa using h0) (by simpa using him))
  exact ⟨lt_of_le_of_ne hre_ge hre_ne.symm,him⟩
end q14.q98
end
noncomputable section
open Complex DirichletCharacter Finset q14
open q14.q41 q14.q35
open q14.q99 q14.q98
open scoped BigOperators
namespace q14.q203
theorem q329 {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hreal:∀ a:ZMod q,(χ a).im=0) (a:ZMod q) :
    χ a=0 ∨ χ a=1 ∨ χ a = -1:=by
  by_cases hu:IsUnit a
  · right
    have hsq : χ a * χ a=1:=by
      have h1:(χ ^ 2) a=(1:DirichletCharacter ℂ q) a:=by
        rw [q196 hreal]
      rw [sq,MulChar.mul_apply,MulChar.one_apply hu] at h1
      exact h1
    have hfac:(χ a-1)*(χ a+1)=0:=by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · left; exact sub_eq_zero.mp h1
    · right; linear_combination hm1
  · left; exact MulChar.map_nonunit χ hu
private lemma q124 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {B δ : ℝ} (hB:(q : ℝ)≤ B) (hδ0:0 < δ) (hδ : δ ≤ 1/4) :
    let σ : ℝ := 1 + δ
    let M : ℝ := 12*B / δ
    1≤ M ∧
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall (σ : ℂ) (1/2)) ∧
    DirichletCharacter.LFunction χ (σ : ℂ)≠0 ∧
    (∀ z∈Metric.closedBall (σ : ℂ) (1/2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) ∧
    (∀ ρ ∈ Metric.closedBall (σ : ℂ) (1/4),
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re≤ (σ : ℂ).re):=by
  intro σ M
  have hq1:(1 : ℝ)≤ (q : ℝ):=by exact_mod_cast NeZero.pos q
  have hB1:1≤ B:=hq1.trans hB
  have hσ1:1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 5/4:=by dsimp only [σ]; linarith
  have hM_ge1:1≤ M:=by
    dsimp only [M]
    rw [le_div_iff₀ hδ0]
    linarith
  have han:AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall (σ : ℂ) (1/2)) :=
    (DifferentiableOn.analyticOnNhd
      (fun z _ =>(DirichletCharacter.differentiableAt_LFunction χ z (.inr hχ)).differentiableWithinAt)
      isOpen_univ).mono (Set.subset_univ _)
  have hnz:DirichletCharacter.LFunction χ (σ : ℂ)≠0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp [hσ1.le])
  have hbd:∀ z∈Metric.closedBall (σ : ℂ) (1/2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M * ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have hre_diff:=abs_le.mp ((Complex.abs_re_le_norm (z-(σ : ℂ))).trans hz)
    have him_diff:=abs_le.mp ((Complex.abs_im_le_norm (z-(σ : ℂ))).trans hz)
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      sub_zero] at hre_diff him_diff
    have hz_strip : ‖DirichletCharacter.LFunction χ z‖ ≤ 6*B:=by
      have h:=q68 hχ (by linarith:1/2≤ z.re) (by linarith:z.re≤ 2)
      have him_abs : |z.im| ≤ 1/2:=abs_le.mpr him_diff
      have hq_nn:(0 : ℝ)≤ (q : ℝ):=by linarith
      nlinarith
    have hinv : ‖1/DirichletCharacter.LFunction χ (σ : ℂ)‖ ≤ 2 / δ := by
      have h:=(q167 χ hσ1 0).2.1
      simp only [Complex.ofReal_zero,mul_zero,add_zero] at h
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      exact h.trans (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    have h1 : ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ ≤ M:=by
      rw [← norm_div,show DirichletCharacter.LFunction χ z/DirichletCharacter.LFunction χ (σ : ℂ) =
          DirichletCharacter.LFunction χ z*(1/DirichletCharacter.LFunction χ (σ : ℂ)) by ring,
        norm_mul]
      calc ‖DirichletCharacter.LFunction χ z‖ * ‖1/DirichletCharacter.LFunction χ (σ : ℂ)‖
          ≤ (6*B)*(2 / δ):=mul_le_mul hz_strip hinv (norm_nonneg _) (by positivity)
        _ =M:=by dsimp only [M]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hnz)).mp h1
  have hzeros:∀ ρ ∈ Metric.closedBall (σ : ℂ) (1/4),
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re≤ (σ : ℂ).re:=by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ)
      (by simp only [Complex.ofReal_re] at hgt; linarith) hρ0
  exact ⟨hM_ge1,han,hnz,hbd,hzeros⟩
private lemma q352:59+24*Real.log (12000 : ℝ)< 500:=by
  have h1:=Real.log_le_log (by norm_num:(0 : ℝ)< 12000) (by norm_num:(12000 : ℝ)≤ 2^14)
  rw [Real.log_pow] at h1
  norm_num at h1
  have hlog2:Real.log 2< 1:=by linarith [Real.log_two_lt_d9]
  linarith
set_option maxHeartbeats 2000000 in
theorem q270 {Q : ℝ} (hQ:2≤ Q)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (hq1:(q₁ : ℝ)≤ Q) (hq2:(q₂ : ℝ)≤ Q)
    (hprim1 : χ₁.IsPrimitive) (hprim2 : χ₂.IsPrimitive)
    (h1_ne : χ₁≠1) (h2_ne : χ₂≠1)
    (hreal1:∀ a,(χ₁ a).im=0) (hreal2:∀ a,(χ₂ a).im=0)
    (hne:q9.of χ₁≠q9.of χ₂)
    {β₁ β₂ : ℝ}
    (hz1:DirichletCharacter.LFunction χ₁ (β₁ : ℂ)=0)
    (hz2:DirichletCharacter.LFunction χ₂ (β₂ : ℂ)=0) :
    min β₁ β₂≤ 1-1/(3000*Real.log (2*Q)):=by
  by_contra hgt; push Not at hgt
  have hlog4:(1.38 : ℝ)< Real.log 4:=by
    have h4:Real.log 4=2*Real.log 2:=by
      rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  set L : ℝ := Real.log (2*Q)
  have hL:(1.38 : ℝ)< L:=lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos:0< L:=by linarith
  set δ : ℝ := 1/(1000*L)
  have hδ0:0 < δ := by positivity
  have hδ_le : δ ≤ 1/4:=by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_small : δ < 1/1000:=by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ : ℝ := 1 + δ
  have hσ1:1 < σ := by linarith
  have hβ1_lt1 : β₁< 1:=by
    by_contra h; push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (.inl h1_ne) (by simpa using h) hz1
  have hβ2_lt1 : β₂< 1:=by
    by_contra h; push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (.inl h2_ne) (by simpa using h) hz2
  set β : ℝ := min β₁ β₂
  have hβ_gt:1 - δ / 3 < β := by
    have hδ3 : δ / 3=1/(3000*L):=by dsimp only [δ]; field_simp [hL_pos.ne']; ring
    linarith
  have hσβ1_le : σ - β₁≤ 1/4:=by
    have : β ≤ β₁:=min_le_left β₁ β₂
    dsimp only [σ]; linarith
  have hσβ2_le : σ - β₂≤ 1/4:=by
    have : β ≤ β₂:=min_le_right β₁ β₂
    dsimp only [σ]; linarith
  have hβ1_mem:(β₁ : ℂ)∈Metric.closedBall (σ : ℂ) (1/4):=by
    rw [Metric.mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_neg (by linarith)]
    linarith
  have hβ2_mem:(β₂ : ℂ)∈Metric.closedBall (σ : ℂ) (1/4):=by
    rw [Metric.mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_neg (by linarith)]
    linarith
  set ψ₁:q9:=⟨q₁,χ₁,hprim1⟩
  set ψ₂:q9:=⟨q₂,χ₂,hprim2⟩
  have hψ_ne : ψ₁ ≠ ψ₂:=by
    intro heq
    apply hne
    rw [show q9.of χ₁ = ψ₁ from q9.q46 ψ₁,
      show q9.of χ₂ = ψ₂ from q9.q46 ψ₂,heq]
  have h12_ne:q16 χ₁ χ₂≠1 :=
    q168 (ψ₁ := ψ₁) (ψ₂ := ψ₂) hreal1 hψ_ne
  obtain ⟨hM1_ge1,han1,hnz1,hbd1,hzeros1⟩ :=
    q124 h1_ne hq1 hδ0 hδ_le
  obtain ⟨hM2_ge1,han2,hnz2,hbd2,hzeros2⟩ :=
    q124 h2_ne hq2 hδ0 hδ_le
  have hq12:((q₁*q₂ : ℕ) : ℝ)≤ Q^2:=by
    push_cast
    have hq1_nn:(0 : ℝ)≤ (q₁ : ℝ):=Nat.cast_nonneg q₁
    have hq2_nn:(0 : ℝ)≤ (q₂ : ℝ):=Nat.cast_nonneg q₂
    nlinarith
  obtain ⟨hM12_ge1,han12,hnz12,hbd12,hzeros12⟩ :=
    q124 h12_ne hq12 hδ0 hδ_le
  set M₁ : ℝ := 12*Q / δ
  set M₁₂ : ℝ := 12*Q^2 / δ
  have hlandau1:=q179 (r:=1/4) (R:=1/2)
    (by norm_num) (by norm_num) hM1_ge1 han1 hnz1 hbd1 hzeros1 hβ1_mem hz1
  have hlandau2:=q179 (r:=1/4) (R:=1/2)
    (by norm_num) (by norm_num) hM2_ge1 han2 hnz2 hbd2 hzeros2 hβ2_mem hz2
  have hlandau12:=q356 (r:=1/4) (R:=1/2)
    (by norm_num) (by norm_num) hM12_ge1 han12 hnz12 hbd12 hzeros12
  have hre_inv1:(1/((σ : ℂ)-(β₁ : ℂ))).re=1/(σ - β₁):=by
    rw [← Complex.ofReal_sub,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
  have hre_inv2:(1/((σ : ℂ)-(β₂ : ℂ))).re=1/(σ - β₂):=by
    rw [← Complex.ofReal_sub,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
  have herr1:((σ : ℂ)-(β₁ : ℂ)).re/(1/2 : ℝ)^2≤ 1:=by
    simp only [Complex.sub_re,Complex.ofReal_re]; norm_num; linarith
  have herr2:((σ : ℂ)-(β₂ : ℂ)).re/(1/2 : ℝ)^2≤ 1:=by
    simp only [Complex.sub_re,Complex.ofReal_re]; norm_num; linarith
  have h8:(2 : ℝ)/(1/4)=8:=by norm_num
  have hbound1:(q39 χ₁ (σ : ℂ)).re≤ 8*Real.log M₁+1-1/(σ - β₁):=by
    unfold q39; rw [hre_inv1,h8] at hlandau1; linarith
  have hbound2:(q39 χ₂ (σ : ℂ)).re≤ 8*Real.log M₁+1-1/(σ - β₂):=by
    unfold q39; rw [hre_inv2,h8] at hlandau2; linarith
  have hbound12:(q39 (q16 χ₁ χ₂) (σ : ℂ)).re≤ 8*Real.log M₁₂:=by
    unfold q39; rwa [h8] at hlandau12
  have hboundZ:(q84 (σ : ℂ)).re≤ 1 / δ + 1:=by
    have h:=q191 hσ1
    have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hσ_sub] at h
  have hpos:=q284 hreal1 hreal2 hσ1
  have hL_le_2Q:L≤ 2*Q:=(Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogM1:Real.log M₁≤ Real.log 12000+2*L:=by
    have hM1_eq:M₁=12000*Q*L:=by dsimp only [M₁,δ]; field_simp [hL_pos.ne']; ring
    have hM1_le:M₁≤ 12000*(2*Q)^2:=by rw [hM1_eq]; nlinarith
    calc Real.log M₁≤ Real.log (12000*(2*Q)^2):=Real.log_le_log (by linarith) hM1_le
      _ =Real.log 12000+Real.log ((2*Q)^2):=Real.log_mul (by norm_num) (by positivity)
      _ =Real.log 12000+2*L:=by rw [Real.log_pow]; push_cast; rfl
  have hlogM12:Real.log M₁₂≤ Real.log 12000+3*L:=by
    have hM12_eq:M₁₂=12000*Q^2*L:=by dsimp only [M₁₂,δ]; field_simp [hL_pos.ne']; ring
    have hM12_le:M₁₂≤ 12000*(2*Q)^3:=by rw [hM12_eq]; nlinarith [sq_nonneg Q]
    calc Real.log M₁₂≤ Real.log (12000*(2*Q)^3):=Real.log_le_log (by linarith) hM12_le
      _ =Real.log 12000+Real.log ((2*Q)^3):=Real.log_mul (by norm_num) (by positivity)
      _ =Real.log 12000+3*L:=by rw [Real.log_pow]; push_cast; rfl
  have herr_tot:3+16*Real.log M₁+8*Real.log M₁₂< 1/(2 * δ):=by
    have h500:500*L=1/(2 * δ):=by dsimp only [δ]; field_simp [hL_pos.ne']; ring
    have hlog_nn:0≤ Real.log (12000 : ℝ):=Real.log_nonneg (by norm_num)
    have hcomb:3+16*Real.log M₁+8*Real.log M₁₂≤ (59+24*Real.log 12000)*L:=by
      nlinarith
    have hlt:=mul_lt_mul_of_pos_right q352 hL_pos
    linarith
  have hd1:1/(σ - β)≤ 1/(σ - β₁) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [min_le_left β₁ β₂])
  have hd2:1/(σ - β)≤ 1/(σ - β₂) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [min_le_right β₁ β₂])
  have hineq:2/(σ - β)< 3/(2 * δ):=by
    have h2:2/(σ - β)=1/(σ - β)+1/(σ - β):=by ring
    have h32:1 / δ + 1/(2 * δ)=3/(2 * δ):=by field_simp [hδ0.ne']; ring
    linarith
  have hσβ_pos:0 < σ - β := by
    have : β < 1:=lt_of_le_of_lt (min_le_left β₁ β₂) hβ1_lt1
    linarith
  have hmul:=(div_lt_div_iff₀ hσβ_pos (by positivity:(0 : ℝ)< 2 * δ)).mp hineq
  have hβ_lt : β < 1 - δ / 3:=by dsimp only [σ] at hmul; linarith
  linarith
end q14.q203
end
noncomputable section
open Complex DirichletCharacter Finset MeasureTheory Set Filter Topology q14
open q14.q7 q14.q41
open q14.q35 q14.q99
open q14.q205 q14.q98
open q14.q203
open scoped BigOperators
namespace q14.q206
def q27 (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p∈n.divisorsAntidiagonal,f p.1*g p.2
def q8 (u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i∈Finset.range (k+1),u i*v (k-i)
theorem q228 (f g : ℕ → ℝ):q27 f g 0=0:=by
  simp [q27]
theorem q150 (f g : ℕ → ℝ):q27 f g 1=f 1*g 1:=by
  simp [q27]
theorem q133 (f g : ℕ → ℝ) (n : ℕ) :
    (q27 f g n : ℂ) =
      LSeries.convolution (fun m=>(f m : ℂ)) (fun m=>(g m : ℂ)) n:=by
  rw [q27,LSeries.convolution_def,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; rfl
theorem q229 (u v : ℕ → ℝ) (k : ℕ):q8 u v k=q8 v u k:=by
  unfold q8
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1:k+1-1-i=k-i:=by omega
  have h2:k-(k-i)=i:=by omega
  rw [h1,h2,mul_comm]
theorem q148 (u v w : ℕ → ℝ) (k : ℕ) :
    q8 (q8 u v) w k=q8 u (q8 v w) k:=by
  unfold q8
  have hL :
      ∑ i∈Finset.range (k+1),(∑ j∈Finset.range (i+1),u j*v (i-j))*w (k-i) =
        ∑ p∈(Finset.range (k+1) ×ˢ Finset.range (k+1)).filter (fun p=>p.1+p.2≤ k),
          u p.1*v p.2*w (k-(p.1+p.2)):=by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ,ℕ => (x.2,x.1-x.2))
      (fun p : ℕ × ℕ => ⟨p.1+p.2,p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨i,j⟩
      simp only [Finset.mem_sigma,Finset.mem_range] at hx
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · intro p hp
      rcases p with ⟨a,b⟩
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
      simp only [Finset.mem_sigma,Finset.mem_range]
      omega
    · intro x hx
      rcases x with ⟨i,j⟩
      simp only [Finset.mem_sigma,Finset.mem_range] at hx
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only))
    · intro p hp
      rcases p with ⟨a,b⟩
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
      exact Prod.ext rfl (by dsimp only; omega)
    · intro x hx
      rcases x with ⟨i,j⟩
      simp only [Finset.mem_sigma,Finset.mem_range] at hx
      have h1:j+(i-j)=i:=by omega
      dsimp only
      rw [h1]
  have hR :
      ∑ j∈Finset.range (k+1),u j * ∑ m∈Finset.range (k-j+1),v m*w (k-j-m) =
        ∑ p∈(Finset.range (k+1) ×ˢ Finset.range (k+1)).filter (fun p=>p.1+p.2≤ k),
          u p.1*v p.2*w (k-(p.1+p.2)):=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ,ℕ => (x.1,x.2))
      (fun p : ℕ × ℕ => ⟨p.1,p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma,Finset.mem_range] at hx
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · intro p hp
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
      simp only [Finset.mem_sigma,Finset.mem_range]
      omega
    · intro _ _; rfl
    · intro _ _; rfl
    · intro x _
      dsimp only
      rw [Nat.sub_sub,mul_assoc]
  rw [hL,hR]
theorem q49 (u : ℕ → ℝ) (k : ℕ) :
    q8 u (fun i=>(0 : ℝ)^i) k=u k:=by
  unfold q8
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    have hik:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos:k-i≠0:=by omega
    dsimp only
    rw [zero_pow hpos,mul_zero]
  · intro hk
    exfalso; exact hk (Finset.mem_range.mpr (Nat.lt_succ_self k))
theorem q135 (k : ℕ) :
    q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i) k=if _root_.Even k then 1 else 0:=by
  induction k with
  | zero=>simp [q8]
  | succ k ih =>
    unfold q8 at ih ⊢
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ i∈Finset.range (k+1),(1 : ℝ)*(-1 : ℝ)^(k+1-(i+1)) =
          ∑ i∈Finset.range (k+1),(1 : ℝ)*(-1 : ℝ)^(k-i):=by
      refine Finset.sum_congr rfl fun i _ => ?_
      have:k+1-(i+1)=k-i:=by omega
      rw [this]
    rw [hshift,ih,Nat.sub_zero,one_mul]
    by_cases hk:_root_.Even k
    · have hne:¬ _root_.Even (k+1):=by
        obtain ⟨m,rfl⟩ := hk; intro ⟨r,hr⟩; omega
      dsimp only
      rw [if_pos hk,if_neg hne,show (-1 : ℝ)^(k+1) = -1 by
        obtain ⟨m,rfl⟩ := hk; rw [pow_succ,← two_mul,pow_mul]; norm_num]
      ring
    · have hev:_root_.Even (k+1):=by
        rcases Nat.even_or_odd k with h | ⟨m,rfl⟩
        · exact absurd h hk
        · exact ⟨m+1,by omega⟩
      dsimp only
      rw [if_neg hk,if_pos hev,show (-1 : ℝ)^(k+1)=1 by
        obtain ⟨m,hm⟩ := hev; rw [hm,← two_mul,pow_mul]; norm_num]
      ring
theorem q219 {u v : ℕ → ℝ} (hu:∀ i,0≤ u i) (hv:∀ i,0≤ v i) (k : ℕ) :
    0≤ q8 u v k :=
  Finset.sum_nonneg fun i _ =>mul_nonneg (hu i) (hv (k-i))
theorem q144 {u v : ℕ → ℝ} (hu:∀ i,0≤ u i) (hv:∀ i,0≤ v i) {i k : ℕ}
    (hik:i≤ k):u i*v (k-i)≤ q8 u v k :=
  Finset.single_le_sum (f:=fun j=>u j*v (k-j))
    (fun j _ =>mul_nonneg (hu j) (hv (k-j))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
theorem q136 {f g : ℕ → ℝ}
    (hf:∀ a b : ℕ,Nat.Coprime a b→ f (a*b)=f a*f b)
    (hg:∀ a b : ℕ,Nat.Coprime a b→ g (a*b)=g a*g b)
    {m n : ℕ} (hcop:Nat.Coprime m n) :
    q27 f g (m*n)=q27 f g m*q27 f g n:=by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [q27]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [q27]
  unfold q27
  rw [Finset.sum_mul_sum,← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun p : ℕ × ℕ => ((Nat.gcd p.1 m,Nat.gcd p.2 m),(Nat.gcd p.1 n,Nat.gcd p.2 n)))
    (fun q:(ℕ × ℕ)×(ℕ × ℕ)=>(q.1.1*q.2.1,q.1.2*q.2.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hpmul,_⟩
    simp only [Finset.mem_product,Nat.mem_divisorsAntidiagonal]
    have h1:p.1∣m*n:=⟨p.2,hpmul.symm⟩
    have h2:p.2∣m*n:=⟨p.1,by linarith⟩
    have hd1:Nat.gcd p.1 m*Nat.gcd p.1 n=p.1:=by
      rw [← Nat.Coprime.gcd_mul p.1 hcop,Nat.gcd_eq_left h1]
    have hd2:Nat.gcd p.2 m*Nat.gcd p.2 n=p.2:=by
      rw [← Nat.Coprime.gcd_mul p.2 hcop,Nat.gcd_eq_left h2]
    have hmul_all :
        (Nat.gcd p.1 m*Nat.gcd p.2 m)*(Nat.gcd p.1 n*Nat.gcd p.2 n)=m*n:=by
      calc (Nat.gcd p.1 m*Nat.gcd p.2 m)*(Nat.gcd p.1 n*Nat.gcd p.2 n)
          = (Nat.gcd p.1 m*Nat.gcd p.1 n)*(Nat.gcd p.2 m*Nat.gcd p.2 n):=by ring
        _ =p.1*p.2:=by rw [hd1,hd2]
        _ =m*n:=hpmul
    have hm_eq:Nat.gcd p.1 m*Nat.gcd p.2 m=m:=by
      have hm_dvd:m∣Nat.gcd p.1 m*Nat.gcd p.2 m:=by
        have hcop_mn:Nat.Coprime m (Nat.gcd p.1 n*Nat.gcd p.2 n) :=
          (hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)).mul_right
            (hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _))
        exact hcop_mn.dvd_of_dvd_mul_right (hmul_all ▸ dvd_mul_right m n)
      have hprod_dvd:Nat.gcd p.1 m*Nat.gcd p.2 m∣m:=by
        have hcop_pn:Nat.Coprime (Nat.gcd p.1 m*Nat.gcd p.2 m) n :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).mul_left
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _))
        exact hcop_pn.dvd_of_dvd_mul_right (hmul_all.symm ▸ dvd_mul_right _ _)
      exact Nat.dvd_antisymm hprod_dvd hm_dvd
    have hn_eq:Nat.gcd p.1 n*Nat.gcd p.2 n=n:=by
      have hmul_m:m*(Nat.gcd p.1 n*Nat.gcd p.2 n)=m*n:=by
        calc m*(Nat.gcd p.1 n*Nat.gcd p.2 n)
            = (Nat.gcd p.1 m*Nat.gcd p.2 m)*(Nat.gcd p.1 n*Nat.gcd p.2 n):=by rw [hm_eq]
          _ =m*n:=hmul_all
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) hmul_m
    exact ⟨⟨hm_eq,hm0⟩,⟨hn_eq,hn0⟩⟩
  · intro q hq
    simp only [Finset.mem_product,Nat.mem_divisorsAntidiagonal] at hq
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_,mul_ne_zero hm0 hn0⟩
    calc q.1.1*q.2.1*(q.1.2*q.2.2)
        = (q.1.1*q.1.2)*(q.2.1*q.2.2):=by ring
      _ =m*n:=by rw [hq.1.1,hq.2.1]
  · intro p hp
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hpmul,_⟩
    have h1:p.1∣m*n:=⟨p.2,hpmul.symm⟩
    have h2:p.2∣m*n:=⟨p.1,by linarith⟩
    ext
    · dsimp only
      rw [← Nat.Coprime.gcd_mul p.1 hcop,Nat.gcd_eq_left h1]
    · dsimp only
      rw [← Nat.Coprime.gcd_mul p.2 hcop,Nat.gcd_eq_left h2]
  · intro q hq
    simp only [Finset.mem_product,Nat.mem_divisorsAntidiagonal] at hq
    have hd11:q.1.1∣m:=⟨q.1.2,hq.1.1.symm⟩
    have hd12:q.1.2∣m:=⟨q.1.1,by linarith⟩
    have hd21:q.2.1∣n:=⟨q.2.2,hq.2.1.symm⟩
    have hd22:q.2.2∣n:=⟨q.2.1,by linarith⟩
    have hc1:Nat.Coprime q.2.1 m:=hcop.symm.coprime_dvd_left hd21
    have hc2:Nat.Coprime q.2.2 m:=hcop.symm.coprime_dvd_left hd22
    have hc3:Nat.Coprime q.1.1 n:=hcop.coprime_dvd_left hd11
    have hc4:Nat.Coprime q.1.2 n:=hcop.coprime_dvd_left hd12
    ext<;>dsimp only
    · rw [hc1.gcd_mul_right_cancel,Nat.gcd_eq_left hd11]
    · rw [hc2.gcd_mul_right_cancel,Nat.gcd_eq_left hd12]
    · rw [hc3.gcd_mul_left_cancel,Nat.gcd_eq_left hd21]
    · rw [hc4.gcd_mul_left_cancel,Nat.gcd_eq_left hd22]
  · intro p hp
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hpmul,_⟩
    have h1:p.1∣m*n:=⟨p.2,hpmul.symm⟩
    have h2:p.2∣m*n:=⟨p.1,by linarith⟩
    have hd1:Nat.gcd p.1 m*Nat.gcd p.1 n=p.1:=by
      rw [← Nat.Coprime.gcd_mul p.1 hcop,Nat.gcd_eq_left h1]
    have hd2:Nat.gcd p.2 m*Nat.gcd p.2 n=p.2:=by
      rw [← Nat.Coprime.gcd_mul p.2 hcop,Nat.gcd_eq_left h2]
    have hc1:Nat.Coprime (Nat.gcd p.1 m) (Nat.gcd p.1 n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc2:Nat.Coprime (Nat.gcd p.2 m) (Nat.gcd p.2 n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    dsimp only
    calc f p.1*g p.2
        = f (Nat.gcd p.1 m*Nat.gcd p.1 n)*g (Nat.gcd p.2 m*Nat.gcd p.2 n):=by
          rw [hd1,hd2]
      _ =(f (Nat.gcd p.1 m)*f (Nat.gcd p.1 n))*(g (Nat.gcd p.2 m)*g (Nat.gcd p.2 n)):=by
          rw [hf _ _ hc1,hg _ _ hc2]
      _ =f (Nat.gcd p.1 m)*g (Nat.gcd p.2 m)*(f (Nat.gcd p.1 n)*g (Nat.gcd p.2 n)):=by
          ring
theorem q103 (f g : ℕ → ℝ) {p : ℕ} (hp:p.Prime) (k : ℕ) :
    q27 f g (p^k)=q8 (fun i=>f (p^i)) (fun i=>g (p^i)) k:=by
  unfold q27 q8
  refine Finset.sum_nbij'
    (fun q : ℕ × ℕ => q.1.factorization p)
    (fun i : ℕ => (p^i,p^(k-i)))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rcases Nat.mem_divisorsAntidiagonal.mp hq with ⟨hqmul,hpk0⟩
    have hd:q.1∣p^k:=⟨q.2,hqmul.symm⟩
    obtain ⟨i,hik,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [hi,hp.factorization_pow,Finsupp.single_eq_same]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hik)
  · intro i hi
    have hik:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_,pow_ne_zero k hp.ne_zero⟩
    rw [← pow_add,Nat.add_sub_of_le hik]
  · intro q hq
    rcases Nat.mem_divisorsAntidiagonal.mp hq with ⟨hqmul,_⟩
    have hd:q.1∣p^k:=⟨q.2,hqmul.symm⟩
    obtain ⟨i,hik,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hfac:q.1.factorization p=i:=by
      rw [hi,hp.factorization_pow,Finsupp.single_eq_same]
    rw [hfac]
    ext
    · exact hi.symm
    · dsimp only
      have hmul:p^i*q.2=p^i*p^(k-i):=by
        calc p^i*q.2=q.1*q.2:=by rw [hi]
          _ =p^k:=hqmul
          _ =p^(i+(k-i)):=by rw [Nat.add_sub_of_le hik]
          _ =p^i*p^(k-i):=pow_add p i (k-i)
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul).symm
  · intro i _
    dsimp only
    rw [hp.factorization_pow,Finsupp.single_eq_same]
  · intro q hq
    rcases Nat.mem_divisorsAntidiagonal.mp hq with ⟨hqmul,_⟩
    have hd:q.1∣p^k:=⟨q.2,hqmul.symm⟩
    obtain ⟨i,hik,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hfac:q.1.factorization p=i:=by
      rw [hi,hp.factorization_pow,Finsupp.single_eq_same]
    have hq2:q.2=p^(k-i):=by
      have hmul:p^i*q.2=p^i*p^(k-i):=by
        calc p^i*q.2=q.1*q.2:=by rw [hi]
          _ =p^k:=hqmul
          _ =p^(i+(k-i)):=by rw [Nat.add_sub_of_le hik]
          _ =p^i*p^(k-i):=pow_add p i (k-i)
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul
    rw [hfac,hi,hq2]
theorem q194 {f : ℕ → ℝ} (hf0:f 0=0) (hf1:0≤ f 1)
    (hmul:∀ a b : ℕ,Nat.Coprime a b→ f (a*b)=f a*f b)
    (hpp:∀ p k : ℕ,p.Prime→ 0≤ f (p^k)):∀ n : ℕ,0≤ f n:=by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · linarith
    rcases eq_or_ne n 1 with rfl | hn1
    · exact hf1
    set p : ℕ := n.minFac
    have hp:p.Prime:=Nat.minFac_prime hn1
    set k : ℕ := n.factorization p
    have hpk_dvd:p^k∣n:=Nat.ordProj_dvd n p
    have hk_pos:1≤ k:=(hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
    have hpk_gt1:1< p^k:=one_lt_pow₀ hp.one_lt (by omega)
    set m : ℕ := n/p^k
    have hn_eq:p^k*m=n:=Nat.mul_div_cancel' hpk_dvd
    have hm_lt:m< n:=Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hpk_gt1
    have hcop:Nat.Coprime (p^k) m :=
      (Nat.coprime_ordCompl hp hn0).pow_left k
    rw [← hn_eq,hmul (p^k) m hcop]
    exact mul_nonneg (hpp p k hp) (ih m hm_lt)
def q15 {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  (χ (n:ZMod q)).re
theorem q104 {q : ℕ} (χ : DirichletCharacter ℂ q):q15 χ 1=1:=by
  simp [q15]
theorem q105 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ) (a b : ℕ) :
    q15 χ (a*b)=q15 χ a*q15 χ b:=by
  unfold q15
  rw [Nat.cast_mul,map_mul,Complex.mul_re,hreal,hreal,mul_zero,sub_zero]
theorem q106 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ) (p i : ℕ) :
    q15 χ (p^i)=(q15 χ p)^i:=by
  induction i with
  | zero=>simp [q104]
  | succ i ih=>rw [pow_succ,pow_succ,q105 hreal,ih]
theorem q131 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ)
    (n : ℕ):q15 χ n=0∨q15 χ n=1∨q15 χ n = -1:=by
  unfold q15
  rcases q329 hreal (n:ZMod q) with h | h | h<;>simp [h]
theorem q127 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ)
    (n : ℕ):(q15 χ n : ℂ) = χ (n:ZMod q) :=
  Complex.ext (by simp [q15]) (by simp only [Complex.ofReal_im]; exact (hreal _).symm)
def q29 {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  q27 (fun _ =>1) (q15 χ) n
theorem q200 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    q29 χ 0=0:=q228 _ _
theorem q139 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    q29 χ 1=1:=by
  rw [q29,q150,q104,one_mul]
theorem q185 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ)
    {m n : ℕ} (hcop:Nat.Coprime m n) :
    q29 χ (m*n)=q29 χ m*q29 χ n :=
  q136 (fun _ _ _ =>(one_mul 1).symm) (fun a b _ =>q105 hreal a b) hcop
theorem q278 {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hreal:q13 χ) {p : ℕ} (hp:p.Prime) (k : ℕ) :
    0≤ q29 χ (p^k)∧(_root_.Even k→ 1≤ q29 χ (p^k)):=by
  rw [q29,q103 _ _ hp k]
  have hfn:(fun i=>q15 χ (p^i))=fun i=>(q15 χ p)^i :=
    funext fun i=>q106 hreal p i
  rw [hfn]
  rcases q131 hreal p with h0 | h1 | hm1
  · rw [h0,q49]; exact ⟨zero_le_one,fun _ =>le_rfl⟩
  · rw [h1]
    have hge:1≤ q8 (fun _ =>(1 : ℝ)) (fun i=>(1 : ℝ)^i) k:=by
      have h0':=q144 (u:=fun _ =>(1 : ℝ)) (v:=fun i=>(1 : ℝ)^i)
        (fun _ =>zero_le_one) (fun _ =>by simp) (Nat.zero_le k)
      simpa using h0'
    exact ⟨zero_le_one.trans hge,fun _ =>hge⟩
  · rw [hm1,q135]
    by_cases hk:_root_.Even k
    · simp [hk]
    · simp [hk]
theorem q357 {q : ℕ} {χ : DirichletCharacter ℂ q} (hreal:q13 χ)
    (n : ℕ):0≤ q29 χ n :=
  q194 (q200 χ) (by rw [q139]; exact zero_le_one)
    (fun _ _ hc=>q185 hreal hc)
    (fun _ k hp=>(q278 hreal hp k).1) n
theorem q126 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hreal:q13 χ) {s : ℂ} (hs:1< s.re) :
    LSeriesSummable (fun n=>(q29 χ n : ℂ)) s ∧
    q30 (q29 χ) s=riemannZeta s*DirichletCharacter.LFunction χ s:=by
  have hsum1:LSeriesSummable (1 : ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
  have hsumχ : LSeriesSummable (fun n : ℕ => χ (n:ZMod q)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hconv_eq :
      (fun n : ℕ => (q29 χ n : ℂ)) =
        LSeries.convolution (1 : ℕ → ℂ) (fun n : ℕ => χ (n:ZMod q)):=by
    funext n
    have h1:(fun _ : ℕ => ((1 : ℝ) : ℂ))=(1 : ℕ → ℂ):=by funext _; simp
    have h2:(fun m : ℕ => (q15 χ m : ℂ))=fun m : ℕ => χ (m:ZMod q) :=
      funext (q127 hreal)
    rw [q29,q133,h1,h2]
  refine ⟨?_,?_⟩
  · rw [hconv_eq]; exact hsum1.convolution hsumχ
  · rw [q81,hconv_eq,LSeries_convolution' hsum1 hsumχ,
      LSeries_one_eq_riemannZeta hs,DirichletCharacter.LFunction_eq_LSeries χ hs]
def q36 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) (n : ℕ) : ℝ :=
  q27 (q29 χ₁) (q27 (q15 χ₂) (q15 (q16 χ₁ χ₂))) n
theorem q204 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    q36 χ₁ χ₂ 0=0:=q228 _ _
theorem q208 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    q36 χ₁ χ₂ 1=1:=by
  rw [q36,q150,q139,q150,q104,q104]
  ring
theorem q101 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂):q13 (q16 χ₁ χ₂):=by
  intro a
  have ha:((a.val : ℕ):ZMod (q₁*q₂))=a:=ZMod.natCast_zmod_val a
  rw [← ha,q138,Complex.mul_im,h1,h2]
  ring
theorem q366 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) (n : ℕ) :
    q15 (q16 χ₁ χ₂) n=q15 χ₁ n*q15 χ₂ n:=by
  unfold q15
  rw [q138,Complex.mul_re,h1,h2]
  ring
theorem q333 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) {m n : ℕ} (hcop:Nat.Coprime m n) :
    q36 χ₁ χ₂ (m*n)=q36 χ₁ χ₂ m*q36 χ₁ χ₂ n:=by
  have h12:q13 (q16 χ₁ χ₂):=q101 h1 h2
  exact q136
    (fun _ _ hc=>q185 h1 hc)
    (fun _ _ hc=>q136 (fun a b _ =>q105 h2 a b)
      (fun a b _ =>q105 h12 a b) hc) hcop
private lemma q303 (α β : ℝ)
    (hα : α = 0 ∨ α = 1 ∨ α = -1) (hβ : β = 0 ∨ β = 1 ∨ β = -1) (k : ℕ) :
    let u:=q8 (q8 (fun _ =>(1 : ℝ)) (fun i => α ^ i))
      (q8 (fun i => β ^ i) (fun i=>(α * β)^i))
    0≤ u k∧(_root_.Even k→ 1≤ u k):=by
  intro u
  have hpos_ge1:∀ (a b : ℕ → ℝ),(∀ i,0≤ a i)→ (∀ i,0≤ b i) →
      (∀ j,_root_.Even j→ 1≤ a j)→ (∀ j,_root_.Even j→ 1≤ b j) →
      0≤ q8 a b k∧(_root_.Even k→ 1≤ q8 a b k):=by
    intro a b ha hb ha1 hb1
    refine ⟨q219 ha hb k,fun hk => ?_⟩
    have h0:=q144 ha hb (Nat.zero_le k)
    rw [Nat.sub_zero] at h0
    have h1:1≤ a 0:=ha1 0 ⟨0,rfl⟩
    have h2:1≤ b k:=hb1 k hk
    nlinarith
  have h1_m1:∀ i,0≤ q8 (fun _ =>(1 : ℝ)) (fun j=>(-1 : ℝ)^j) i:=fun i=>by
    rw [q135]; split_ifs<;>norm_num
  have h1_m1_ev:∀ j,_root_.Even j→ 1≤ q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i) j:=fun j hj=>by
    rw [q135,if_pos hj]
  have h1_1:∀ i,0≤ q8 (fun _ =>(1 : ℝ)) (fun j=>(1 : ℝ)^j) i:=fun i =>
    q219 (fun _ =>zero_le_one) (fun _ =>by simp) i
  have h1_1_ev:∀ j,_root_.Even j→ 1≤ q8 (fun _ =>(1 : ℝ)) (fun i=>(1 : ℝ)^i) j:=fun j _ =>by
    have h0:=q144 (u:=fun _ =>(1 : ℝ)) (v:=fun i=>(1 : ℝ)^i)
      (fun _ =>zero_le_one) (fun _ =>by simp) (Nat.zero_le j)
    simpa using h0
  rcases hα with rfl | rfl | rfl
  ·
    have hu_eq:u k=q8 (fun _ =>(1 : ℝ)) (fun i => β ^ i) k:=by
      dsimp only [u]
      have h1:q8 (fun _ =>(1 : ℝ)) (fun i=>(0 : ℝ)^i)=fun _ =>(1 : ℝ) :=
        funext fun m=>q49 _ m
      have h2:q8 (fun i => β ^ i) (fun i=>((0 : ℝ) * β)^i)=fun i => β ^ i :=
        funext fun m=>by simpa only [zero_mul] using q49 (fun i => β ^ i) m
      rw [h1,h2]
    rw [hu_eq]
    rcases hβ with rfl | rfl | rfl
    · rw [q49]; exact ⟨zero_le_one,fun _ =>le_rfl⟩
    · exact ⟨h1_1 k,h1_1_ev k⟩
    · exact ⟨h1_m1 k,h1_m1_ev k⟩
  ·
    rcases hβ with rfl | rfl | rfl
    · have hu_eq:u k=q8 (fun _ =>(1 : ℝ)) (fun i=>(1 : ℝ)^i) k:=by
        dsimp only [u]
        have h2:q8 (fun i=>(0 : ℝ)^i) (fun i=>((1 : ℝ)*0)^i)=fun i=>(0 : ℝ)^i :=
          funext fun m=>by simpa only [mul_zero] using q49 (fun i=>(0 : ℝ)^i) m
        rw [h2,q49]
      rw [hu_eq]; exact ⟨h1_1 k,h1_1_ev k⟩
    · have hu_eq:u k=q8 (q8 (fun _ =>(1 : ℝ)) (fun i=>(1 : ℝ)^i))
          (q8 (fun _ =>(1 : ℝ)) (fun i=>(1 : ℝ)^i)) k:=by
        dsimp only [u]
        have h1:(fun i=>(1 : ℝ)^i)=fun _ =>(1 : ℝ):=funext fun _ =>one_pow _
        simp only [one_mul]; rw [h1]
      rw [hu_eq]
      exact hpos_ge1 _ _ h1_1 h1_1 h1_1_ev h1_1_ev
    ·
      have hu_eq:u k=q8 (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i))
          (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i)) k:=by
        dsimp only [u]
        have h1:(fun i=>(1 : ℝ)^i)=fun _ =>(1 : ℝ):=funext fun _ =>one_pow _
        simp only [one_mul]
        rw [h1]
        have hstep :
            q8 (q8 (fun _ =>(1 : ℝ)) (fun _ =>(1 : ℝ)))
              (q8 (fun i=>(-1 : ℝ)^i) (fun i=>(-1 : ℝ)^i)) k =
            q8 (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i))
              (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i)) k:=by
          rw [q148]
          have hmid :
              q8 (fun _ =>(1 : ℝ)) (q8 (fun i=>(-1 : ℝ)^i) (fun i=>(-1 : ℝ)^i)) =
              q8 (fun i=>(-1 : ℝ)^i) (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i)):=by
            funext m
            rw [← q148]
            exact q229 (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i))
              (fun i=>(-1 : ℝ)^i) m
          rw [hmid,← q148]
        exact hstep
      rw [hu_eq]
      exact hpos_ge1 _ _ h1_m1 h1_m1 h1_m1_ev h1_m1_ev
  ·
    rcases hβ with rfl | rfl | rfl
    · have hu_eq:u k=q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i) k:=by
        dsimp only [u]
        have h2:q8 (fun i=>(0 : ℝ)^i) (fun i=>((-1 : ℝ)*0)^i)=fun i=>(0 : ℝ)^i :=
          funext fun m=>by simpa only [mul_zero] using q49 (fun i=>(0 : ℝ)^i) m
        rw [h2,q49]
      rw [hu_eq]; exact ⟨h1_m1 k,h1_m1_ev k⟩
    ·
      have hu_eq:u k=q8 (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i))
          (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i)) k:=by
        dsimp only [u]
        have h1:(fun i=>(1 : ℝ)^i)=fun _ =>(1 : ℝ):=funext fun _ =>one_pow _
        simp only [mul_one]; rw [h1]
      rw [hu_eq]
      exact hpos_ge1 _ _ h1_m1 h1_m1 h1_m1_ev h1_m1_ev
    ·
      have hu_eq:u k=q8 (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i))
          (q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i)) k:=by
        dsimp only [u]
        have h1:(fun i=>((-1 : ℝ) * -1)^i)=fun _ =>(1 : ℝ):=by
          funext i; norm_num
        rw [h1]
        have hc:q8 (fun i=>(-1 : ℝ)^i) (fun _ =>(1 : ℝ)) =
            q8 (fun _ =>(1 : ℝ)) (fun i=>(-1 : ℝ)^i) :=
          funext fun m=>q229 _ _ m
        rw [hc]
      rw [hu_eq]
      exact hpos_ge1 _ _ h1_m1 h1_m1 h1_m1_ev h1_m1_ev
theorem q279 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) {p : ℕ} (hp:p.Prime) (k : ℕ) :
    0≤ q36 χ₁ χ₂ (p^k)∧(_root_.Even k→ 1≤ q36 χ₁ χ₂ (p^k)):=by
  have h12:q13 (q16 χ₁ χ₂):=q101 h1 h2
  rw [q36,q103 _ _ hp k]
  have hf1:(fun i=>q29 χ₁ (p^i)) =
      q8 (fun _ =>(1 : ℝ)) (fun i=>(q15 χ₁ p)^i):=by
    funext i
    rw [q29,q103 _ _ hp i]
    congr 1; funext j; exact q106 h1 p j
  have hf2:(fun i=>q27 (q15 χ₂) (q15 (q16 χ₁ χ₂)) (p^i)) =
      q8 (fun i=>(q15 χ₂ p)^i)
        (fun i=>(q15 χ₁ p*q15 χ₂ p)^i):=by
    funext i
    rw [q103 _ _ hp i]
    congr 1
    · funext j; exact q106 h2 p j
    · funext j; rw [q106 h12 p j,q366 h1 h2 p]
  rw [hf1,hf2]
  exact q303 (q15 χ₁ p) (q15 χ₂ p)
    (q131 h1 p) (q131 h2 p) k
theorem q360 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) (n : ℕ) :
    0≤ q36 χ₁ χ₂ n :=
  q194 (q204 χ₁ χ₂)
    (by rw [q208]; exact zero_le_one)
    (fun _ _ hc=>q333 h1 h2 hc)
    (fun _ k hp=>(q279 h1 h2 hp k).1) n
theorem q187 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (h1:q13 χ₁) (h2:q13 χ₂) {s : ℂ} (hs:1< s.re) :
    LSeriesSummable (fun n=>(q36 χ₁ χ₂ n : ℂ)) s ∧
    q30 (q36 χ₁ χ₂) s =
      riemannZeta s*DirichletCharacter.LFunction χ₁ s *
        DirichletCharacter.LFunction χ₂ s*DirichletCharacter.LFunction (q16 χ₁ χ₂) s:=by
  have h12:q13 (q16 χ₁ χ₂):=q101 h1 h2
  obtain ⟨hsum1,heq1⟩ := q126 h1 hs
  have hsum2:LSeriesSummable (fun n : ℕ => χ₂ (n:ZMod q₂)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ₂ hs
  have hsum12:LSeriesSummable (fun n : ℕ => q16 χ₁ χ₂ (n:ZMod (q₁*q₂))) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re (q16 χ₁ χ₂) hs
  have hconv2_eq :
      (fun n : ℕ => (q27 (q15 χ₂) (q15 (q16 χ₁ χ₂)) n : ℂ)) =
        LSeries.convolution (fun n : ℕ => χ₂ (n:ZMod q₂))
          (fun n : ℕ => q16 χ₁ χ₂ (n:ZMod (q₁*q₂))):=by
    funext n
    rw [q133]
    congr 1
    · funext m; exact q127 h2 m
    · funext m; exact q127 h12 m
  have hsum_rhs :
      LSeriesSummable (fun n : ℕ => (q27 (q15 χ₂) (q15 (q16 χ₁ χ₂)) n : ℂ)) s:=by
    rw [hconv2_eq]; exact hsum2.convolution hsum12
  have hconv_all :
      (fun n : ℕ => (q36 χ₁ χ₂ n : ℂ)) =
        LSeries.convolution (fun n : ℕ => (q29 χ₁ n : ℂ))
          (fun n : ℕ => (q27 (q15 χ₂) (q15 (q16 χ₁ χ₂)) n : ℂ)):=by
    funext n; exact q133 _ _ n
  refine ⟨?_,?_⟩
  · rw [hconv_all]; exact hsum1.convolution hsum_rhs
  · rw [q81,hconv_all,LSeries_convolution' hsum1 hsum_rhs,
      ← q81,heq1,hconv2_eq,LSeries_convolution' hsum2 hsum12,
      DirichletCharacter.LFunction_eq_LSeries χ₂ hs,
      DirichletCharacter.LFunction_eq_LSeries (q16 χ₁ χ₂) hs]
    ring
private lemma q334 (m : ℕ) :
    ∀ s : ℂ,s≠1 →
      iteratedDeriv m (fun z : ℂ => (z-1)⁻¹) s =
        (-1 : ℂ)^m*(m.factorial : ℂ)*((s-1)⁻¹)^(m+1):=by
  induction m with
  | zero =>
    intro s _
    simp
  | succ m ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hopen:IsOpen ({(1 : ℂ)}ᶜ):=isClosed_singleton.isOpen_compl
    have hev :
        iteratedDeriv m (fun z : ℂ => (z-1)⁻¹) =ᶠ[𝓝 s]
          fun z : ℂ => (-1 : ℂ)^m*(m.factorial : ℂ)*((z-1)⁻¹)^(m+1):=by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact ih z hz
    rw [hev.deriv_eq]
    have hsub_ne:s-1≠0:=sub_ne_zero.mpr hs
    have hd1:HasDerivAt (fun z : ℂ => (z-1)⁻¹) (-(s-1)⁻¹ ^ 2) s:=by
      have h:=((hasDerivAt_id s).sub_const (1 : ℂ)).inv hsub_ne
      exact h.congr_deriv (by simp only [id]; field_simp [hsub_ne])
    have hd2:HasDerivAt (fun z : ℂ => ((z-1)⁻¹)^(m+1))
        (((m+1 : ℕ) : ℂ)*((s-1)⁻¹)^m*(-(s-1)⁻¹ ^ 2)) s :=
      hd1.pow (m+1)
    have hd3:=hd2.const_mul ((-1 : ℂ)^m*(m.factorial : ℂ))
    rw [hd3.deriv,Nat.factorial_succ]
    push_cast
    ring
set_option maxHeartbeats 2000000 in
theorem q305 {a : ℕ → ℝ} (ha0:a 0=0) (ha1:1≤ a 1)
    (ha_nn:∀ n,0≤ a n)
    (hconv:∀ x : ℝ,1< x→ LSeriesSummable (fun n=>(a n : ℂ)) (x : ℂ))
    {F G : ℂ → ℂ} {lam M : ℝ} (hM_nn:0≤ M)
    (hG_diff:DifferentiableOn ℂ G {s : ℂ | 0< s.re})
    (hGF:∀ s : ℂ,0< s.re→ s≠1→ G s=F s-(lam : ℂ)/(s-1))
    (hagree:∀ s : ℂ,1< s.re→ F s=q30 a s)
    (hM_bd:∀ s∈Metric.sphere (2 : ℂ) (3/2),‖G s‖ ≤ M)
    {β : ℝ} (hβ_lo:3/4 ≤ β) (hβ_hi : β < 1) {K : ℕ} (hK:1≤ K) :
    1-(lam/(1 - β))*(2 - β)^K-6*M*(2*(2 - β)/3)^K≤ (F (β : ℂ)).re:=by
  set R:NNReal:=⟨3/2,by norm_num⟩
  have hR_pos:(0:NNReal)< R:=by change (0 : ℝ)< 3/2; norm_num
  have hR_val:(R : ℝ)=3/2:=rfl
  have hsub:Metric.closedBall (2 : ℂ) (R : ℝ)⊆{s : ℂ | 0< s.re}:=by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm,hR_val] at hz
    have hre:=abs_le.mp ((Complex.abs_re_le_norm (z-2)).trans hz)
    simp only [Complex.sub_re,Complex.re_ofNat] at hre
    show 0< z.re
    linarith
  have hpow:HasFPowerSeriesOnBall G (cauchyPowerSeries G (2 : ℂ) (R : ℝ)) (2 : ℂ) (R:ENNReal) :=
    (hG_diff.mono hsub).hasFPowerSeriesOnBall hR_pos
  set u : ℝ := 2 - β
  have hu_gt1:1< u:=by dsimp only [u]; linarith
  have hu_le:u≤ 5/4:=by dsimp only [u]; linarith
  have hu_pos:0< u:=by linarith
  have hβ_mem:(β : ℂ)∈Metric.eball (2 : ℂ) (R:ENNReal):=by
    rw [Metric.mem_eball,edist_dist]
    have hd:dist (β : ℂ) (2 : ℂ)=u:=by
      rw [Complex.dist_eq,show (β : ℂ)-2=((-(u : ℝ) : ℝ) : ℂ) by dsimp only [u]; push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hu_pos]
    rw [hd,ENNReal.ofReal_lt_coe_iff hu_pos.le]
    change u< 3/2
    linarith
  have hhasSum:=hpow.hasSum_sub hβ_mem
  have hev_G:G =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ => q30 a s-(lam : ℂ)*(s-1)⁻¹ := by
    have hopen:IsOpen {s : ℂ | 1< s.re}:=isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num:(1 : ℝ)< (2 : ℂ).re)] with s hs
    have hs0:0< s.re:=zero_lt_one.trans hs
    have hs1:s≠1:=fun h=>by
      have:=congrArg Complex.re h; simp at this; linarith
    rw [hGF s hs0 hs1,hagree s hs,div_eq_mul_inv]
  let b : ℕ → ℝ := fun m =>
    (∑' n : ℕ,a n*(Real.log (n : ℝ))^m*(n : ℝ)^(-2 : ℝ))/(m.factorial : ℝ)
  have hb_nn:∀ m : ℕ,0≤ b m:=fun m=>by
    refine div_nonneg (tsum_nonneg fun n => ?_) (Nat.cast_nonneg _)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ha0]
    · have hn1:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      exact mul_nonneg (mul_nonneg (ha_nn n) (pow_nonneg (Real.log_nonneg hn1) m))
        (Real.rpow_nonneg (zero_le_one.trans hn1) _)
  have hb0_ge1:1≤ b 0:=by
    dsimp only [b]
    rw [Nat.factorial_zero,Nat.cast_one,div_one]
    have hsumm:Summable (fun n : ℕ => a n*(Real.log (n : ℝ))^0*(n : ℝ)^(-2 : ℝ)) :=
      q332 ha0 ha_nn hconv (by norm_num:(1 : ℝ)< 2) 0
    have hle:=hsumm.le_tsum 1 fun n _ =>by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [ha0]
      · have hn1:(1 : ℝ)≤ (n : ℝ):=Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        exact mul_nonneg (mul_nonneg (ha_nn n) (by simp))
          (Real.rpow_nonneg (zero_le_one.trans hn1) _)
    have h1:a 1*(Real.log ((1 : ℕ) : ℝ))^0*((1 : ℕ) : ℝ)^(-2 : ℝ)=a 1:=by
      simp
    rw [h1] at hle
    exact ha1.trans hle
  have hterm_eq:∀ m : ℕ,
      cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2) =
        (((b m-lam)*u^m : ℝ) : ℂ):=by
    intro m
    have hdiff:(β : ℂ)-2=(-((u : ℝ) : ℂ)):=by dsimp only [u]; push_cast; ring
    have hfac:=hpow.factorial_smul ((β : ℂ)-2) m
    have hmult:(iteratedFDeriv ℂ m G (2 : ℂ)) (fun _ =>(β : ℂ)-2) =
        (-((u : ℝ) : ℂ))^m*iteratedDeriv m G (2 : ℂ):=by
      rw [hdiff]
      have h1:(fun _ :Fin m=>(-((u : ℝ) : ℂ)))=fun _ =>(-((u : ℝ) : ℂ)) • (1 : ℂ):=by
        ext; simp
      rw [h1,ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul,← iteratedDeriv_eq_iteratedFDeriv]
    have hm0:(m.factorial : ℂ)≠0:=by exact_mod_cast m.factorial_ne_zero
    have hdiv:cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2) =
        ((-1 : ℂ)^m*iteratedDeriv m G (2 : ℂ)/(m.factorial : ℂ))*(u : ℂ)^m:=by
      rw [nsmul_eq_mul,hmult] at hfac
      have hdiv':cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2) =
          (-((u : ℝ) : ℂ))^m*iteratedDeriv m G (2 : ℂ)/(m.factorial : ℂ) :=
        (eq_div_iff hm0).mpr (by rw [mul_comm,hfac])
      rw [hdiv',show (-((u : ℝ) : ℂ))^m=(-1 : ℂ)^m*(u : ℂ)^m by rw [← mul_pow]; ring]
      ring
    rw [hdiv,hev_G.iteratedDeriv_eq m]
    have hcd1:ContDiffAt ℂ m (q30 a) (2 : ℂ):=by
      have hfun:q30 a=LSeries (fun n=>(a n : ℂ)):=funext (q81 a)
      rw [hfun]
      have habs:LSeries.abscissaOfAbsConv (fun n=>(a n : ℂ))≤ (1:EReal) :=
        LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hconv
      have hopen:IsOpen {s : ℂ | 1< s.re}:=isOpen_lt continuous_const Complex.continuous_re
      have hdiff:DifferentiableOn ℂ (LSeries (fun n=>(a n : ℂ))) {s : ℂ | 1< s.re}:=by
        intro z hz
        have hlt:LSeries.abscissaOfAbsConv (fun n=>(a n : ℂ))< (z.re:EReal) :=
          lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
        exact (LSeries_hasDerivAt hlt).differentiableAt.differentiableWithinAt
      exact (hdiff.analyticAt (hopen.mem_nhds (by norm_num:(1 : ℝ)< (2 : ℂ).re))).contDiffAt.of_le
        le_top
    have hcd2:ContDiffAt ℂ m (fun s : ℂ => (lam : ℂ)*(s-1)⁻¹) (2 : ℂ):=by
      have h21:(2 : ℂ)-1≠0:=by norm_num
      exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv h21)
    have hsub_deriv :
        iteratedDeriv m (fun s : ℂ => q30 a s-(lam : ℂ)*(s-1)⁻¹) (2 : ℂ) =
          iteratedDeriv m (q30 a) (2 : ℂ) -
            (lam : ℂ)*iteratedDeriv m (fun s : ℂ => (s-1)⁻¹) (2 : ℂ):=by
      rw [iteratedDeriv_fun_sub hcd1 hcd2,iteratedDeriv_const_mul_field]
    rw [hsub_deriv,q334 m 2 (by norm_num),
      show (2 : ℂ)-1=1 by norm_num,inv_one,one_pow,mul_one]
    have hdir:=q277 ha0 hconv (by norm_num:(1 : ℝ)< 2) m
    have hdir2:(-1 : ℂ)^m*iteratedDeriv m (q30 a) (2 : ℂ) =
        ((b m*(m.factorial : ℝ) : ℝ) : ℂ):=by
      dsimp only [b]
      have hfac_ne:(m.factorial : ℝ)≠0:=Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [div_mul_cancel₀ _ hfac_ne]
      simpa using hdir
    have hneg_sq:(-1 : ℂ)^m*(-1 : ℂ)^m=1:=by
      rw [← mul_pow]; norm_num
    have hcoeff :
        (-1 : ℂ)^m*(iteratedDeriv m (q30 a) (2 : ℂ) -
            (lam : ℂ)*((-1 : ℂ)^m*(m.factorial : ℂ)))/(m.factorial : ℂ) =
          ((b m-lam : ℝ) : ℂ):=by
      rw [mul_sub,hdir2,
        show (-1 : ℂ)^m*((lam : ℂ)*((-1 : ℂ)^m*(m.factorial : ℂ))) =
          ((-1 : ℂ)^m*(-1 : ℂ)^m)*((lam : ℂ)*(m.factorial : ℂ)) by ring,
        hneg_sq,one_mul]
      push_cast
      field_simp [hm0]
    rw [hcoeff]
    push_cast
    rfl
  set r : ℝ := 2*u/3
  have hr_pos:0< r:=by positivity
  have hr_le:r≤ 5/6:=by dsimp only [r]; linarith
  have hr_lt1:r< 1:=by linarith
  have hterm_norm:∀ m : ℕ,
      ‖cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2)‖ ≤ M*r^m:=by
    intro m
    have hint_le :
        (2*Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2*Real.pi,‖G (circleMap (2 : ℂ) (R : ℝ) θ)‖ ≤ M:=by
      have hcont:ContinuousOn (fun θ : ℝ => ‖G (circleMap (2 : ℂ) (R : ℝ) θ)‖)
          (Set.uIcc 0 (2*Real.pi)):=by
        refine ContinuousOn.norm (hG_diff.continuousOn.comp (continuous_circleMap _ _).continuousOn ?_)
        intro θ _
        exact hsub (Metric.sphere_subset_closedBall (circleMap_mem_sphere (2 : ℂ) (by positivity) θ))
      have hmono :
          ∫ θ in (0 : ℝ)..2*Real.pi,‖G (circleMap (2 : ℂ) (R : ℝ) θ)‖ ≤
            ∫ _θ in (0 : ℝ)..2*Real.pi,M:=by
        refine intervalIntegral.integral_mono_on (by positivity) hcont.intervalIntegrable
          intervalIntegrable_const fun θ _ => ?_
        exact hM_bd _ (circleMap_mem_sphere (2 : ℂ) (by positivity) θ)
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hmono
      have h2pi_pos:0< 2*Real.pi:=by positivity
      calc (2*Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2*Real.pi,‖G (circleMap (2 : ℂ) (R : ℝ) θ)‖
          ≤ (2*Real.pi)⁻¹ * (2*Real.pi*M) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
        _ =M:=by field_simp [h2pi_pos.ne']
    have hnorm_v : ‖(β : ℂ)-2‖ = u:=by
      rw [show (β : ℂ)-2=((-(u : ℝ) : ℝ) : ℂ) by dsimp only [u]; push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hu_pos]
    calc ‖cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2)‖
        ≤ ‖cauchyPowerSeries G (2 : ℂ) (R : ℝ) m‖ * ∏ _i:Fin m,‖(β : ℂ)-2‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries G (2 : ℂ) (R : ℝ) m‖ * u^m:=by
          simp [hnorm_v]
      _ ≤ (((2*Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2*Real.pi,‖G (circleMap (2 : ℂ) (R : ℝ) θ)‖) *
            |(R : ℝ)|⁻¹ ^ m)*u^m:=by
          gcongr
          exact norm_cauchyPowerSeries_le _ _ _ _
      _ ≤ (M*(3/2 : ℝ)⁻¹ ^ m)*u^m:=by
          rw [hR_val] at hint_le
          rw [hR_val,abs_of_pos (by norm_num:(0 : ℝ)< 3/2)]
          gcongr
      _ =M*r^m:=by
          rw [mul_assoc,← mul_pow]
          dsimp only [r]
          congr 2; ring
  have hsplit :
      (∑ m∈Finset.range K,cauchyPowerSeries G (2 : ℂ) (R : ℝ) m (fun _ =>(β : ℂ)-2)) +
        (∑' m : ℕ,cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)) =
      G (β : ℂ):=by
    rw [hhasSum.summable.sum_add_tsum_nat_add K,hhasSum.tsum_eq]
  have hre_split :
      (G (β : ℂ)).re =
        (∑ m∈Finset.range K,(b m-lam)*u^m) +
          (∑' m : ℕ,cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)).re:=by
    have h:=congrArg Complex.re hsplit.symm
    rw [Complex.add_re,Complex.re_sum] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hterm_eq m,Complex.ofReal_re]
  have hfin_ge:1-lam*(u^K-1)/(u-1) ≤ ∑ m∈Finset.range K,(b m-lam)*u^m:=by
    have hsep :
        ∑ m∈Finset.range K,(b m-lam)*u^m =
          (∑ m∈Finset.range K,b m*u^m)-lam * ∑ m∈Finset.range K,u^m:=by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ =>by ring
    have hb_sum:1 ≤ ∑ m∈Finset.range K,b m*u^m:=by
      have h0:=Finset.single_le_sum (f:=fun m=>b m*u^m)
        (fun m _ =>mul_nonneg (hb_nn m) (pow_nonneg hu_pos.le m))
        (Finset.mem_range.mpr hK)
      simp only [pow_zero,mul_one] at h0
      exact hb0_ge1.trans h0
    have hgeom : ∑ m∈Finset.range K,u^m=(u^K-1)/(u-1) :=
      geom_sum_eq hu_gt1.ne' K
    rw [hsep,hgeom,mul_div_assoc]
    linarith
  have htail_le :
      ‖∑' m : ℕ,cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)‖ ≤
        6*M*r^K:=by
    have hsumm_geom:Summable (fun m : ℕ => M*r^(m+K)):=by
      have h1:Summable (fun m : ℕ => r^m):=summable_geometric_of_lt_one hr_pos.le hr_lt1
      simpa only [pow_add,← mul_assoc] using h1.mul_right (r^K) |>.mul_left M
    have hsumm_tail :
        Summable (fun m : ℕ =>
          cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)) :=
      Summable.of_norm_bounded hsumm_geom fun m=>hterm_norm (m+K)
    have h1:=norm_tsum_le_tsum_norm hsumm_tail.norm
    have h2 :
        ∑' m : ℕ,‖cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)‖ ≤
          ∑' m : ℕ,M*r^(m+K) :=
      hsumm_tail.norm.tsum_le_tsum (fun m=>hterm_norm (m+K)) hsumm_geom
    have h3 : ∑' m : ℕ,M*r^(m+K)=M*r^K*(1-r)⁻¹ := by
      have hrew:(fun m : ℕ => M*r^(m+K))=fun m : ℕ => (M*r^K)*r^m:=by
        funext m; rw [pow_add]; ring
      rw [hrew,tsum_mul_left,tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have hinv_le:(1-r)⁻¹ ≤ 6:=by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖∑' m : ℕ,cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)‖
        ≤ M*r^K*(1-r)⁻¹ := (h1.trans h2).trans_eq h3
      _ ≤ M*r^K*6:=mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ =6*M*r^K:=by ring
  have htail_re :
      -(6*M*r^K) ≤
        (∑' m : ℕ,cauchyPowerSeries G (2 : ℂ) (R : ℝ) (m+K) (fun _ =>(β : ℂ)-2)).re:=by
    have h:=(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans htail_le)
    linarith
  have hGF_β := hGF (β : ℂ) (by simp; linarith) (by
    intro h; have:=congrArg Complex.re h; simp at this; linarith)
  have hF_re:(F (β : ℂ)).re=(G (β : ℂ)).re-lam/(1 - β):=by
    have h1:F (β : ℂ)=G (β : ℂ)+(lam : ℂ)/((β : ℂ)-1):=by linear_combination -hGF_β
    have h2:((lam : ℂ)/((β : ℂ)-1)).re = -lam/(1 - β):=by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
      have hne:1 - β ≠ 0:=by linarith
      have hne' : β - 1≠0:=by linarith
      field_simp [hne,hne']; ring
    rw [h1,Complex.add_re,h2]; ring
  have halg :
      1-lam*(u^K-1)/(u-1)-lam/(1 - β)=1-(lam/(1 - β))*u^K:=by
    have hu1:u-1=1 - β := by dsimp only [u]; ring
    have hne:1 - β ≠ 0:=by linarith
    rw [hu1]
    field_simp [hne]; ring
  linarith
theorem q170 {a : ℕ → ℝ} (ha0:a 0=0) (ha1:1≤ a 1)
    (ha_nn:∀ n,0≤ a n)
    (hconv:∀ x : ℝ,1< x→ LSeriesSummable (fun n=>(a n : ℂ)) (x : ℂ))
    {F G : ℂ → ℂ} {lam M : ℝ} (hM1:1≤ M)
    (hG_diff:DifferentiableOn ℂ G {s : ℂ | 0< s.re})
    (hGF:∀ s : ℂ,0< s.re→ s≠1→ G s=F s-(lam : ℂ)/(s-1))
    (hagree:∀ s : ℂ,1< s.re→ F s=q30 a s)
    (hM_bd:∀ s∈Metric.sphere (2 : ℂ) (3/2),‖G s‖ ≤ M)
    {β : ℝ} (hβ_lo:3/4 ≤ β) (hβ_hi : β < 1) (hF_nonpos:(F (β : ℂ)).re≤ 0) :
    (1 - β)/(4*(12*M)^(6*(1 - β)))≤ lam:=by
  set u : ℝ := 2 - β
  have hu_gt1:1< u:=by dsimp only [u]; linarith
  have hu_le:u≤ 5/4:=by dsimp only [u]; linarith
  have hu_pos:0< u:=by linarith
  set r : ℝ := 2*u/3
  have hr_pos:0< r:=by positivity
  have hr_le:r≤ 5/6:=by dsimp only [r]; linarith
  have hrinv_ge:(6/5 : ℝ)≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr_pos]; linarith
  have hlog_rinv_ge:(1/6 : ℝ)≤ Real.log r⁻¹ := by
    have h1:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0 : ℝ)< 6/5)
    have h2:Real.log (6/5 : ℝ)≤ Real.log r⁻¹ := Real.log_le_log (by norm_num) hrinv_ge
    norm_num at h1
    linarith
  have hlog_rinv_pos:0< Real.log r⁻¹ := by linarith
  have h12M_gt1:(1 : ℝ)< 12*M:=by linarith
  have h12M_pos:(0 : ℝ)< 12*M:=by linarith
  have hlog12M_pos:0< Real.log (12*M):=Real.log_pos h12M_gt1
  set xK : ℝ := Real.log (12*M)/Real.log r⁻¹
  have hxK_pos:0< xK:=div_pos hlog12M_pos hlog_rinv_pos
  set K : ℕ := Nat.ceil xK
  have hK1:1≤ K:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxK_pos).ne'
  have hK_ge:xK≤ (K : ℝ):=Nat.le_ceil xK
  have hK_lt:(K : ℝ)< xK+1:=Nat.ceil_lt_add_one hxK_pos.le
  have htail_half:6*M*r^K≤ 1/2:=by
    have hlog_le:Real.log (12*M)≤ (K : ℝ)*Real.log r⁻¹ := by
      have h:=mul_le_mul_of_nonneg_right hK_ge hlog_rinv_pos.le
      rwa [div_mul_cancel₀ _ hlog_rinv_pos.ne'] at h
    have hexp:=Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log h12M_pos,Real.exp_nat_mul,Real.exp_log (inv_pos.mpr hr_pos),inv_pow] at hexp
    have hpow_pos:0< r^K:=pow_pos hr_pos K
    have hmul:=mul_le_mul_of_nonneg_right hexp hpow_pos.le
    rw [inv_mul_cancel₀ hpow_pos.ne'] at hmul
    linarith
  have huK_le:u^K≤ 2*(12*M)^(6*(1 - β)):=by
    have hlog_u_pos:0< Real.log u:=Real.log_pos hu_gt1
    have hlog_u_le:Real.log u≤ 1 - β := by
      have h:=Real.log_le_sub_one_of_pos hu_pos
      dsimp only [u] at h; linarith
    have hratio:Real.log u/Real.log r⁻¹ ≤ 6*(1 - β):=by
      rw [div_le_iff₀ hlog_rinv_pos]
      have h1β : 0≤ 1 - β := by linarith
      nlinarith
    have hK_log:(K : ℝ)*Real.log u≤ 6*(1 - β)*Real.log (12*M)+Real.log u:=by
      have h1:(K : ℝ)*Real.log u≤ (xK+1)*Real.log u :=
        mul_le_mul_of_nonneg_right hK_lt.le hlog_u_pos.le
      have h2:xK*Real.log u=Real.log (12*M)*(Real.log u/Real.log r⁻¹):=by
        dsimp only [xK]; ring
      have h3:Real.log (12*M)*(Real.log u/Real.log r⁻¹) ≤
          Real.log (12*M)*(6*(1 - β)) :=
        mul_le_mul_of_nonneg_left hratio hlog12M_pos.le
      linarith
    have hexp:=Real.exp_le_exp.mpr hK_log
    rw [Real.exp_nat_mul,Real.exp_log hu_pos,Real.exp_add,Real.exp_log hu_pos,
      mul_comm (6*(1 - β)),← Real.rpow_def_of_pos h12M_pos] at hexp
    have hpow_nn:0≤ (12*M)^(6*(1 - β)):=Real.rpow_nonneg h12M_pos.le _
    nlinarith
  have hest:=q305 ha0 ha1 ha_nn hconv (by linarith) hG_diff hGF
    hagree hM_bd hβ_lo hβ_hi hK1
  have h1β_pos:0< 1 - β := by linarith
  have hprod_ge:1/2≤ (lam/(1 - β))*u^K:=by
    dsimp only [u,r] at hest htail_half ⊢
    linarith
  have hlam_pos:0< lam:=by
    by_contra hle; push Not at hle
    have h1:lam/(1 - β)≤ 0:=div_nonpos_of_nonpos_of_nonneg hle h1β_pos.le
    have h2:(lam/(1 - β))*u^K≤ 0:=mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg hu_pos.le K)
    linarith
  have hprod_le:(lam/(1 - β))*u^K≤ (lam/(1 - β))*(2*(12*M)^(6*(1 - β))) :=
    mul_le_mul_of_nonneg_left huK_le (div_nonneg hlam_pos.le h1β_pos.le)
  have hden_pos:0< 4*(12*M)^(6*(1 - β)):=by positivity
  rw [div_le_iff₀ hden_pos]
  have h1:1/2≤ (lam/(1 - β))*(2*(12*M)^(6*(1 - β))):=hprod_ge.trans hprod_le
  have h2:=mul_le_mul_of_nonneg_right h1 h1β_pos.le
  have h3:(lam/(1 - β))*(2*(12*M)^(6*(1 - β)))*(1 - β) =
      lam*(2*(12*M)^(6*(1 - β))):=by
    field_simp [h1β_pos.ne']
  rw [h3] at h2
  linarith
theorem q353 {σ : ℝ} (h0:0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re< 0∧(riemannZeta (σ : ℂ)).im=0:=by
  have hs0:0< (σ : ℂ).re:=by simpa using h0
  have hs1:(σ : ℂ)≠1:=fun h=>by
    have:=congrArg Complex.re h; simp at this; linarith
  have hem:=q78 hs0 hs1
  have hint_real :
      ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-(σ : ℂ)-1) =
        ((∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1) : ℝ) : ℂ):=by
    have hof :
        ∫ t in Ioi (1 : ℝ),((q6 t*t^(-σ - 1) : ℝ) : ℂ) =
          ((∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    rw [Complex.ofReal_mul,show -(σ : ℂ)-1=((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow ht0.le]
  have hζ_eq :
      riemannZeta (σ : ℂ) =
        (((1/(σ - 1)+1 - σ * ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1) : ℝ)) : ℂ):=by
    have h:=eq_add_of_sub_eq hem
    rw [h,hint_real]
    push_cast
    ring
  rw [hζ_eq,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨?_,rfl⟩
  have hint_nn:0 ≤ ∫ t in Ioi (1 : ℝ),q6 t*t^(-σ - 1):=by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0:0< t:=zero_lt_one.trans ht
    have hfr_nn:0≤ q6 t:=by
      unfold q6
      exact sub_nonneg.mpr (Nat.floor_le ht0.le)
    exact mul_nonneg hfr_nn (Real.rpow_nonneg ht0.le _)
  have hfrac_neg:1/(σ - 1)+1< 0:=by
    have hden : σ - 1< 0:=by linarith
    have heq:1/(σ - 1)+1 = σ / (σ - 1):=by field_simp [hden.ne]; ring
    rw [heq]
    exact div_neg_of_pos_of_neg h0 hden
  nlinarith
theorem q175 {s : ℂ} (hs:s∈Metric.sphere (2 : ℂ) (3/2)) :
    ‖riemannZeta s‖ ≤ 10:=by
  rw [Metric.mem_sphere,dist_eq_norm] at hs
  have hre_diff:=abs_le.mp ((Complex.abs_re_le_norm (s-2)).trans hs.le)
  simp only [Complex.sub_re,Complex.re_ofNat] at hre_diff
  have hs_re:1/2≤ s.re:=by linarith
  have hs_pos:0< s.re:=by linarith
  have hs_norm : ‖s‖ ≤ 7/2:=by
    have h:=norm_add_le (s-2) 2
    rw [sub_add_cancel,hs,show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    linarith
  have hs1_ge:(1/2 : ℝ) ≤ ‖s-1‖ := by
    have h:=norm_add_le (s-1) (-1)
    have h1:(s-1)+(-1 : ℂ)=s-2:=by ring
    rw [h1,hs,norm_neg,norm_one] at h
    linarith
  have hs1_ne:s≠1:=fun h=>by subst h; norm_num at hs1_ge
  have hem:=q78 hs_pos hs1_ne
  have hζ : riemannZeta s =
      1/(s-1)+1-s * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1):=by
    linear_combination hem
  rw [hζ]
  have hinv : ‖(1 : ℂ)/(s-1)‖ ≤ 2:=by
    rw [norm_div,norm_one]
    have:=one_div_le_one_div_of_le (by norm_num:(0 : ℝ)< 1/2) hs1_ge
    linarith
  have htail : ‖∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ ≤ 2:=by
    have h:=q322 (a:=1) le_rfl hs_pos
    rw [Real.one_rpow] at h
    have h2:1/s.re≤ 2:=by rw [div_le_iff₀ hs_pos]; linarith
    exact h.trans h2
  calc ‖1/(s-1)+1-s * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖
      ≤ ‖(1 : ℂ)/(s-1)+1‖ +
        ‖s * ∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)/(s-1)‖ + ‖(1 : ℂ)‖) +
        ‖s‖ * ‖∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ (2+1)+(7/2)*2:=by
        rw [norm_one]
        have hmul : ‖s‖ * ‖∫ t in Ioi (1 : ℝ),((q6 t : ℝ) : ℂ)*(t : ℂ)^(-s-1)‖ ≤
            (7/2)*2 :=
          mul_le_mul hs_norm htail (norm_nonneg _) (by norm_num)
        linarith
    _ =10:=by norm_num
theorem q96 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs:s∈Metric.sphere (2 : ℂ) (3/2)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 15*(q : ℝ):=by
  have hq1:(1 : ℝ)≤ (q : ℝ):=by exact_mod_cast NeZero.pos q
  rw [Metric.mem_sphere,dist_eq_norm] at hs
  have hre_diff:=abs_le.mp ((Complex.abs_re_le_norm (s-2)).trans hs.le)
  have him_diff:=abs_le.mp ((Complex.abs_im_le_norm (s-2)).trans hs.le)
  simp only [Complex.sub_re,Complex.re_ofNat,Complex.sub_im,Complex.im_ofNat,
    sub_zero] at hre_diff him_diff
  by_cases hre2:s.re≤ 2
  · have hstrip:=q68 hχ (by linarith:1/2≤ s.re) hre2
    have him : |s.im| ≤ 3/2:=abs_le.mpr him_diff
    nlinarith
  · push Not at hre2
    have hgt1:1< s.re:=by linarith
    have h1:=(q167 χ hgt1 s.im).1
    have hs_eq:(s.re : ℂ)+I*(s.im : ℂ)=s:=by
      apply Complex.ext<;>simp
    rw [hs_eq] at h1
    have hdiv:s.re/(s.re-1)≤ 2:=by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
def q89 (H : ℂ → ℂ) (s : ℂ) : ℂ :=
  dslope q58 1 s*H s+dslope H 1 s
theorem q181 {H : ℂ → ℂ} (hH:Differentiable ℂ H) :
    DifferentiableOn ℂ (q89 H) {s : ℂ | 0< s.re}:=by
  have hopen:IsOpen {s : ℂ | 0< s.re}:=isOpen_lt continuous_const Complex.continuous_re
  have hmem:{s : ℂ | 0< s.re} ∈ 𝓝 (1 : ℂ):=hopen.mem_nhds (by norm_num)
  have h1:DifferentiableOn ℂ (dslope q58 1) {s : ℂ | 0< s.re} :=
    (Complex.differentiableOn_dslope hmem).mpr q340
  have h2:DifferentiableOn ℂ (dslope H 1) {s : ℂ | 0< s.re} :=
    ((Complex.differentiableOn_dslope univ_mem).mpr hH.differentiableOn).mono (Set.subset_univ _)
  exact (h1.mul hH.differentiableOn).add h2
theorem q222 {H : ℂ → ℂ} {s : ℂ} (hs:0< s.re) (hs1:s≠1) :
    q89 H s=riemannZeta s*H s-H 1/(s-1):=by
  unfold q89
  rw [dslope_of_ne _ hs1,dslope_of_ne _ hs1,slope_def_field,slope_def_field,
    q417,q328 hs hs1]
  have hne:s-1≠0:=sub_ne_zero.mpr hs1
  field_simp [hne]
  ring
theorem q280 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal:q13 χ) {δ : ℝ} (hδ0:0 < δ) (hδ : δ ≤ 1/4)
    (hL_nn:0≤ (DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ)).re) :
    δ / (4*(2400*(q : ℝ))^(6 * δ))≤ (DirichletCharacter.LFunction χ 1).re:=by
  have hq2:2≤ q:=q97 hχ
  have hqR:(2 : ℝ)≤ (q : ℝ):=by exact_mod_cast hq2
  set lam : ℝ := (DirichletCharacter.LFunction χ 1).re
  have hlam_eq:(lam : ℂ)=DirichletCharacter.LFunction χ 1 :=
    Complex.ext (by simp [lam]) (by simp [(q67 χ hχ hreal).2])
  set F : ℂ → ℂ := fun s=>riemannZeta s*DirichletCharacter.LFunction χ s
  set G : ℂ → ℂ := q89 (DirichletCharacter.LFunction χ)
  set M : ℝ := 200*(q : ℝ)
  have hM1:1≤ M:=by dsimp only [M]; linarith
  have hG_diff:DifferentiableOn ℂ G {s : ℂ | 0< s.re} :=
    q181 (DirichletCharacter.differentiable_LFunction hχ)
  have hGF:∀ s : ℂ,0< s.re→ s≠1→ G s=F s-(lam : ℂ)/(s-1):=by
    intro s hs hs1
    dsimp only [G,F]
    rw [q222 hs hs1,hlam_eq]
  have hM_bd:∀ s∈Metric.sphere (2 : ℂ) (3/2),‖G s‖ ≤ M:=by
    intro s hs
    have hs_re:0< s.re:=by
      rw [Metric.mem_sphere,dist_eq_norm] at hs
      have hre:=abs_le.mp ((Complex.abs_re_le_norm (s-2)).trans hs.le)
      simp only [Complex.sub_re,Complex.re_ofNat] at hre; linarith
    have hs1_ge:(1/2 : ℝ) ≤ ‖s-1‖ := by
      rw [Metric.mem_sphere,dist_eq_norm] at hs
      have h:=norm_add_le (s-1) (-1)
      have h1:(s-1)+(-1 : ℂ)=s-2:=by ring
      rw [h1,hs,norm_neg,norm_one] at h; linarith
    have hs1_ne:s≠1:=fun h=>by subst h; norm_num at hs1_ge
    rw [hGF s hs_re hs1_ne]
    have hζ := q175 hs
    have hL:=q96 hχ hs
    have hL1 : ‖DirichletCharacter.LFunction χ 1‖ ≤ 6*(q : ℝ):=by
      have h:=q68 hχ (s:=1) (by norm_num) (by norm_num)
      simp only [Complex.one_im,abs_zero,zero_add] at h
      linarith
    have hinv : ‖(lam : ℂ)/(s-1)‖ ≤ 12*(q : ℝ):=by
      rw [hlam_eq,norm_div,div_le_iff₀ (by linarith)]
      nlinarith
    calc ‖riemannZeta s*DirichletCharacter.LFunction χ s-(lam : ℂ)/(s-1)‖
        ≤ ‖riemannZeta s‖ * ‖DirichletCharacter.LFunction χ s‖ + ‖(lam : ℂ)/(s-1)‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 10*(15*(q : ℝ))+12*(q : ℝ):=by
          gcongr
      _ ≤ M:=by dsimp only [M]; linarith
  set β : ℝ := 1 - δ
  have hβ_lo:3/4 ≤ β := by dsimp only [β]; linarith
  have hβ_hi : β < 1:=by dsimp only [β]; linarith
  have hF_nonpos:(F (β : ℂ)).re≤ 0:=by
    dsimp only [F]
    have hζ := q353 (by linarith:0 < β) hβ_hi
    have hL_im:=q123 hχ hreal (by linarith:0 < β)
    rw [Complex.mul_re,hζ.2,hL_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hζ.1.le hL_nn
  have hest:=q170
    (q200 χ) (by rw [q139]) (q357 hreal)
    (fun x hx=>(q126 hreal (by simpa using hx)).1)
    hM1 hG_diff hGF (fun s hs=>(q126 hreal hs).2.symm)
    hM_bd hβ_lo hβ_hi hF_nonpos
  have h1β : 1 - β = δ := by dsimp only [β]; ring
  have h12M:12*M=2400*(q : ℝ):=by dsimp only [M]; ring
  rwa [h1β,h12M] at hest
theorem q276 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal:q13 χ) {δ : ℝ} (hδ0:0 < δ) (hδ : δ ≤ 1/4)
    (hnozero:∀ σ : ℝ,1 - δ ≤ σ → σ < 1→ DirichletCharacter.LFunction χ (σ : ℂ)≠0) :
    δ / (4*(2400*(q : ℝ))^(6 * δ))≤ (DirichletCharacter.LFunction χ 1).re:=by
  apply q280 hχ hreal hδ0 hδ
  by_contra hneg; push Not at hneg
  have hpos1:0< (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re:=by
    simpa using (q67 χ hχ hreal).1
  have hcont:ContinuousOn (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re)
      (Set.Icc (1 - δ) 1) :=
    (Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal)).continuousOn
  have hmem:(0 : ℝ)∈Set.Icc
      (DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ)).re
      (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re :=
    ⟨hneg.le,hpos1.le⟩
  obtain ⟨β,hβ_mem,hβ_re⟩ := intermediate_value_Icc (by linarith:1 - δ ≤ 1) hcont hmem
  have hβ_lt1 : β < 1:=lt_of_le_of_ne hβ_mem.2 fun h1=>by rw [h1] at hβ_re; linarith
  have hβ_pos:0 < β := by linarith [hβ_mem.1]
  have hβ_im:=q123 hχ hreal hβ_pos
  have hzero:DirichletCharacter.LFunction χ (β : ℂ)=0 :=
    Complex.ext (by simpa using hβ_re) (by simpa using hβ_im)
  exact hnozero β hβ_mem.1 hβ_lt1 hzero
theorem q171 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal:q13 χ) {δ : ℝ} (hδ0:0 < δ) (hδ : δ ≤ 1/4)
    (hlt:(DirichletCharacter.LFunction χ 1).re < δ / (4*(2400*(q : ℝ))^(6 * δ))) :
    ∃ β : ℝ,1 - δ ≤ β ∧ β < 1∧DirichletCharacter.LFunction χ (β : ℂ)=0:=by
  by_contra hno
  push Not at hno
  have hge:=q276 hχ hreal hδ0 hδ hno
  linarith
set_option maxHeartbeats 2000000 in
theorem q274 {ε : ℝ} (hε0:0 < ε) (hε : ε < 1/4)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (hprim1 : χ₁.IsPrimitive) (hprim2 : χ₂.IsPrimitive)
    (hreal1:q13 χ₁) (hreal2:q13 χ₂)
    (h1ne : χ₁≠1) (h2ne : χ₂≠1)
    (hne:q9.of χ₁≠q9.of χ₂) :
    ¬ ((DirichletCharacter.LFunction χ₁ 1).re< (ε / 100000)/(q₁ : ℝ) ^ ε ∧
       (DirichletCharacter.LFunction χ₂ 1).re< (ε / 100000)/(q₂ : ℝ) ^ ε):=by
  suffices hsym:∀ {r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂]
      {φ₁:DirichletCharacter ℂ r₁} {φ₂:DirichletCharacter ℂ r₂},
      r₁≤ r₂ → φ₁.IsPrimitive → φ₂.IsPrimitive →
      q13 φ₁→ q13 φ₂ → φ₁≠1 → φ₂≠1 →
      q9.of φ₁≠q9.of φ₂ →
      ¬ ((DirichletCharacter.LFunction φ₁ 1).re< (ε / 100000)/(r₁ : ℝ) ^ ε ∧
         (DirichletCharacter.LFunction φ₂ 1).re< (ε / 100000)/(r₂ : ℝ) ^ ε) by
    rcases le_total q₁ q₂ with hle | hle
    · exact hsym hle hprim1 hprim2 hreal1 hreal2 h1ne h2ne hne
    · intro ⟨h1,h2⟩
      exact hsym hle hprim2 hprim1 hreal2 hreal1 h2ne h1ne hne.symm ⟨h2,h1⟩
  intro r₁ r₂ _ _ φ₁ φ₂ hr_le hprim1 hprim2 hreal1 hreal2 h1ne h2ne hne ⟨hlt1,hlt2⟩
  have hr1_ge2:2≤ r₁:=q97 h1ne
  have hr2_ge2:2≤ r₂:=q97 h2ne
  have hr1_R:(2 : ℝ)≤ (r₁ : ℝ):=by exact_mod_cast hr1_ge2
  have hr2_R:(2 : ℝ)≤ (r₂ : ℝ):=by exact_mod_cast hr2_ge2
  have hr_leR:(r₁ : ℝ)≤ (r₂ : ℝ):=by exact_mod_cast hr_le
  set η : ℝ := ε / 24
  have hη0:0 < η := by positivity
  have hη_le : η ≤ 1/4:=by dsimp only [η]; linarith
  have h6η_eq:6 * η = ε / 4:=by dsimp only [η]; ring
  have hstep1:∀ {r : ℕ} [NeZero r],(2 : ℝ)≤ (r : ℝ) →
      (ε / 100000)/(r : ℝ) ^ ε ≤ η / (4*(2400*(r : ℝ))^(6 * η)):=by
    intro r _ hr
    have h2400:(2400 : ℝ)^(6 * η)≤ 50:=by
      have h1:(2400 : ℝ)^(6 * η)≤ (2400 : ℝ)^(1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [h6η_eq]; linarith)
      have h2:(2400 : ℝ)^(1/2 : ℝ)≤ 50:=by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      exact h1.trans h2
    have hr_pow:(r : ℝ)^(6 * η)≤ (r : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [h6η_eq]; linarith)
    have hprod:4*(2400*(r : ℝ))^(6 * η)≤ 200*(r : ℝ) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h1:(2400 : ℝ)^(6 * η)*(r : ℝ)^(6 * η)≤ 50*(r : ℝ) ^ ε :=
        mul_le_mul h2400 hr_pow (Real.rpow_nonneg (by linarith) _) (by norm_num)
      linarith
    have hden_pos:0< 4*(2400*(r : ℝ))^(6 * η):=by positivity
    calc (ε / 100000)/(r : ℝ) ^ ε
        ≤ η / (200*(r : ℝ) ^ ε):=by
          dsimp only [η]
          rw [show (ε / 24)/(200*(r : ℝ) ^ ε)=(ε / 4800)/(r : ℝ) ^ ε by ring]
          exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      _ ≤ η / (4*(2400*(r : ℝ))^(6 * η)) :=
          div_le_div_of_nonneg_left hη0.le hden_pos hprod
  obtain ⟨β₁,hβ₁_lo,hβ₁_lt1,hz1⟩ :=
    q171 h1ne hreal1 hη0 hη_le (hlt1.trans_le (hstep1 hr1_R))
  obtain ⟨β₂,hβ₂_lo,hβ₂_lt1,hz2⟩ :=
    q171 h2ne hreal2 hη0 hη_le (hlt2.trans_le (hstep1 hr2_R))
  set β : ℝ := min β₁ β₂
  have hβ_lo:1 - η ≤ β := le_min hβ₁_lo hβ₂_lo
  have hβ_hi : β < 1:=lt_of_le_of_lt (min_le_left β₁ β₂) hβ₁_lt1
  have hβ_ge34:3/4 ≤ β := by linarith
  have hpage:=q270 (Q:=(r₂ : ℝ)) hr2_R
    hr_leR le_rfl hprim1 hprim2 h1ne h2ne hreal1 hreal2 hne hz1 hz2
  have h1β_ge:1/(3000*Real.log (2*(r₂ : ℝ)))≤ 1 - β := by linarith
  have h1β_le:1 - β ≤ η := by linarith
  set ψ₁:q9:=⟨r₁,φ₁,hprim1⟩
  set ψ₂:q9:=⟨r₂,φ₂,hprim2⟩
  have hψ_ne : ψ₁ ≠ ψ₂:=by
    intro heq; apply hne
    rw [show q9.of φ₁ = ψ₁ from q9.q46 ψ₁,
      show q9.of φ₂ = ψ₂ from q9.q46 ψ₂,heq]
  have h12_ne:q16 φ₁ φ₂≠1 :=
    q168 (ψ₁ := ψ₁) (ψ₂ := ψ₂) hreal1 hψ_ne
  have hreal12:q13 (q16 φ₁ φ₂):=q101 hreal1 hreal2
  set H : ℂ → ℂ := fun s =>
    DirichletCharacter.LFunction φ₁ s*DirichletCharacter.LFunction φ₂ s *
      DirichletCharacter.LFunction (q16 φ₁ φ₂) s
  have hH_diff:Differentiable ℂ H :=
    ((DirichletCharacter.differentiable_LFunction h1ne).mul
      (DirichletCharacter.differentiable_LFunction h2ne)).mul
      (DirichletCharacter.differentiable_LFunction h12_ne)
  have hL1_pos:=q67 φ₁ h1ne hreal1
  have hL2_pos:=q67 φ₂ h2ne hreal2
  have hL12_pos:=q67 (q16 φ₁ φ₂) h12_ne hreal12
  set lam : ℝ :=
    (DirichletCharacter.LFunction φ₁ 1).re*(DirichletCharacter.LFunction φ₂ 1).re *
      (DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re
  have hH1_eq:(lam : ℂ)=H 1:=by
    dsimp only [lam,H]
    have h1:((DirichletCharacter.LFunction φ₁ 1).re : ℂ)=DirichletCharacter.LFunction φ₁ 1 :=
      Complex.ext (by simp) (by simp [hL1_pos.2])
    have h2:((DirichletCharacter.LFunction φ₂ 1).re : ℂ)=DirichletCharacter.LFunction φ₂ 1 :=
      Complex.ext (by simp) (by simp [hL2_pos.2])
    have h3:((DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re : ℂ) =
        DirichletCharacter.LFunction (q16 φ₁ φ₂) 1 :=
      Complex.ext (by simp) (by simp [hL12_pos.2])
    push_cast; rw [h1,h2,h3]
  set F : ℂ → ℂ := fun s=>riemannZeta s*H s
  set G : ℂ → ℂ := q89 H
  set M : ℝ := 40000*((r₁ : ℝ)*(r₂ : ℝ))^2
  have hM1:1≤ M:=by
    have h4:(4 : ℝ)≤ (r₁ : ℝ)*(r₂ : ℝ):=by nlinarith
    dsimp only [M]; nlinarith
  have hG_diff:DifferentiableOn ℂ G {s : ℂ | 0< s.re}:=q181 hH_diff
  have hGF:∀ s : ℂ,0< s.re→ s≠1→ G s=F s-(lam : ℂ)/(s-1):=by
    intro s hs hs1
    dsimp only [G,F]
    rw [q222 hs hs1,hH1_eq]
  have hM_bd:∀ s∈Metric.sphere (2 : ℂ) (3/2),‖G s‖ ≤ M:=by
    intro s hs
    have hs_re:0< s.re:=by
      rw [Metric.mem_sphere,dist_eq_norm] at hs
      have hre:=abs_le.mp ((Complex.abs_re_le_norm (s-2)).trans hs.le)
      simp only [Complex.sub_re,Complex.re_ofNat] at hre; linarith
    have hs1_ge:(1/2 : ℝ) ≤ ‖s-1‖ := by
      rw [Metric.mem_sphere,dist_eq_norm] at hs
      have h:=norm_add_le (s-1) (-1)
      have h1:(s-1)+(-1 : ℂ)=s-2:=by ring
      rw [h1,hs,norm_neg,norm_one] at h; linarith
    have hs1_ne:s≠1:=fun h=>by subst h; norm_num at hs1_ge
    rw [hGF s hs_re hs1_ne]
    have hζ := q175 hs
    have hL1:=q96 h1ne hs
    have hL2:=q96 h2ne hs
    have hL12 : ‖DirichletCharacter.LFunction (q16 φ₁ φ₂) s‖ ≤ 15*((r₁ : ℝ)*(r₂ : ℝ)):=by
      simpa [Nat.cast_mul] using q96 h12_ne hs
    have hHs : ‖H s‖ ≤ 3375*((r₁ : ℝ)*(r₂ : ℝ))^2:=by
      dsimp only [H]
      rw [norm_mul,norm_mul]
      have h1 : ‖DirichletCharacter.LFunction φ₁ s‖ * ‖DirichletCharacter.LFunction φ₂ s‖ ≤
          (15*(r₁ : ℝ))*(15*(r₂ : ℝ)) :=
        mul_le_mul hL1 hL2 (norm_nonneg _) (by positivity)
      have h2:=mul_le_mul h1 hL12 (norm_nonneg _) (by positivity)
      linarith
    have hH1_norm : ‖H 1‖ ≤ 216*((r₁ : ℝ)*(r₂ : ℝ))^2:=by
      dsimp only [H]
      rw [norm_mul,norm_mul]
      have hb1 : ‖DirichletCharacter.LFunction φ₁ 1‖ ≤ 6*(r₁ : ℝ):=by
        have h:=q68 h1ne (s:=1) (by norm_num) (by norm_num)
        simp only [Complex.one_im,abs_zero,zero_add] at h; linarith
      have hb2 : ‖DirichletCharacter.LFunction φ₂ 1‖ ≤ 6*(r₂ : ℝ):=by
        have h:=q68 h2ne (s:=1) (by norm_num) (by norm_num)
        simp only [Complex.one_im,abs_zero,zero_add] at h; linarith
      have hb12 : ‖DirichletCharacter.LFunction (q16 φ₁ φ₂) 1‖ ≤ 6*((r₁ : ℝ)*(r₂ : ℝ)):=by
        have h:=q68 h12_ne (s:=1) (by norm_num) (by norm_num)
        simp only [Complex.one_im,abs_zero,zero_add,Nat.cast_mul] at h; nlinarith
      have h1:=mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      have h2:=mul_le_mul h1 hb12 (norm_nonneg _) (by positivity)
      linarith
    have hinv : ‖(lam : ℂ)/(s-1)‖ ≤ 432*((r₁ : ℝ)*(r₂ : ℝ))^2:=by
      rw [hH1_eq,norm_div,div_le_iff₀ (by linarith)]
      nlinarith
    calc ‖riemannZeta s*H s-(lam : ℂ)/(s-1)‖
        ≤ ‖riemannZeta s‖ * ‖H s‖ + ‖(lam : ℂ)/(s-1)‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 10*(3375*((r₁ : ℝ)*(r₂ : ℝ))^2)+432*((r₁ : ℝ)*(r₂ : ℝ))^2:=by
          gcongr
      _ ≤ M:=by dsimp only [M]; nlinarith
  have hagree:∀ s : ℂ,1< s.re→ F s=q30 (q36 φ₁ φ₂) s:=by
    intro s hs
    have h:=(q187 hreal1 hreal2 hs).2
    dsimp only [F,H]
    rw [h]; ring
  have hF_zero:(F (β : ℂ)).re≤ 0:=by
    have h0:F (β : ℂ)=0:=by
      dsimp only [F,H,β]
      rcases min_choice β₁ β₂ with hβeq | hβeq
      · rw [hβeq,hz1]; ring
      · rw [hβeq,hz2]; ring
    rw [h0,Complex.zero_re]
  have hest:=q170
    (q204 φ₁ φ₂) (by rw [q208]) (q360 hreal1 hreal2)
    (fun x hx=>(q187 hreal1 hreal2 (by simpa using hx)).1)
    hM1 hG_diff hGF hagree hM_bd hβ_ge34 hβ_hi hF_zero
  have h6_1β : 6*(1 - β) ≤ ε / 4:=by linarith
  have h12M_le:(12*M)^(6*(1 - β))≤ 700*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by
    have h12M_eq:12*M=480000*((r₁ : ℝ)*(r₂ : ℝ))^2:=by dsimp only [M]; ring
    rw [h12M_eq,Real.mul_rpow (by norm_num) (by positivity)]
    have h480:(480000 : ℝ)^(6*(1 - β))≤ 700:=by
      have h1:(480000 : ℝ)^(6*(1 - β))≤ (480000 : ℝ)^(1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2:(480000 : ℝ)^(1/2 : ℝ)≤ 700:=by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      exact h1.trans h2
    have hpow2:(((r₁ : ℝ)*(r₂ : ℝ))^2)^(6*(1 - β))≤ ((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by
      rw [← Real.rpow_natCast ((r₁ : ℝ)*(r₂ : ℝ)) 2,← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by push_cast; linarith)
    exact mul_le_mul h480 hpow2 (Real.rpow_nonneg (by positivity) _) (by norm_num)
  have hlog2r2_pos:0< Real.log (2*(r₂ : ℝ)):=Real.log_pos (by linarith)
  have hlam_lo :
      1/(8400000*Real.log (2*(r₂ : ℝ))*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))≤ lam:=by
    have hden_pos:0< 4*(12*M)^(6*(1 - β)):=by positivity
    have h1:(1/(3000*Real.log (2*(r₂ : ℝ))))/(4*(700*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))) ≤
        (1 - β)/(4*(12*M)^(6*(1 - β))):=by
      calc (1/(3000*Real.log (2*(r₂ : ℝ))))/(4*(700*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2)))
          ≤ (1 - β)/(4*(700*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))) :=
            div_le_div_of_nonneg_right h1β_ge (by positivity)
        _ ≤ (1 - β)/(4*(12*M)^(6*(1 - β))) :=
            div_le_div_of_nonneg_left (by linarith) hden_pos (by linarith)
    have h2:(1/(3000*Real.log (2*(r₂ : ℝ)))) /
          (4*(700*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))) =
        1/(8400000*Real.log (2*(r₂ : ℝ))*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2)):=by
      field_simp [hlog2r2_pos.ne',(Real.rpow_pos_of_pos (by positivity:(0 : ℝ)< (r₁ : ℝ)*(r₂ : ℝ)) _).ne']
      ring
    rw [← h2]
    exact h1.trans hest
  have hL12_up:(DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re≤ 10*Real.log (2*(r₂ : ℝ)):=by
    have hup:=q296 h12_ne (s:=1) (by simp) (by simp)
    simp only [Complex.one_im,abs_zero,zero_add,Nat.cast_mul] at hup
    have hre:(DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re ≤
        5*Real.log ((r₁ : ℝ)*(r₂ : ℝ)*2) :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hup
    have hlog_sq:Real.log ((r₁ : ℝ)*(r₂ : ℝ)*2)≤ 2*Real.log (2*(r₂ : ℝ)):=by
      have hsq:(r₁ : ℝ)*(r₂ : ℝ)*2≤ (2*(r₂ : ℝ))^2:=by nlinarith
      have h1:=Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    linarith
  have hlam_up :
      lam< 10*(ε / 100000)^2*Real.log (2*(r₂ : ℝ))/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε := by
    have hmul12 :
        (DirichletCharacter.LFunction φ₁ 1).re*(DirichletCharacter.LFunction φ₂ 1).re <
          ((ε / 100000)/(r₁ : ℝ) ^ ε)*((ε / 100000)/(r₂ : ℝ) ^ ε) :=
      mul_lt_mul'' hlt1 hlt2 hL1_pos.1.le hL2_pos.1.le
    have hprod_eq :
        ((ε / 100000)/(r₁ : ℝ) ^ ε)*((ε / 100000)/(r₂ : ℝ) ^ ε) =
          (ε / 100000)^2/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε := by
      rw [Real.mul_rpow (by linarith) (by linarith)]
      ring
    rw [hprod_eq] at hmul12
    have h3 :
        (DirichletCharacter.LFunction φ₁ 1).re*(DirichletCharacter.LFunction φ₂ 1).re *
          (DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re <
        ((ε / 100000)^2/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε)*(10*Real.log (2*(r₂ : ℝ))):=by
      calc (DirichletCharacter.LFunction φ₁ 1).re*(DirichletCharacter.LFunction φ₂ 1).re *
              (DirichletCharacter.LFunction (q16 φ₁ φ₂) 1).re
          ≤ (DirichletCharacter.LFunction φ₁ 1).re*(DirichletCharacter.LFunction φ₂ 1).re *
              (10*Real.log (2*(r₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left hL12_up (mul_nonneg hL1_pos.1.le hL2_pos.1.le)
        _ < ((ε / 100000)^2/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε)*(10*Real.log (2*(r₂ : ℝ))) :=
            mul_lt_mul_of_pos_right hmul12 (by positivity)
    dsimp only [lam]
    linarith [show ((ε / 100000)^2/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε)*(10*Real.log (2*(r₂ : ℝ))) =
        10*(ε / 100000)^2*Real.log (2*(r₂ : ℝ))/((r₁ : ℝ)*(r₂ : ℝ)) ^ ε by ring]
  have hlog_sq_bd:(Real.log (2*(r₂ : ℝ)))^2≤ (64 / ε ^ 2)*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by
    have hlog1:Real.log (2*(r₂ : ℝ))≤ (2*(r₂ : ℝ))^(ε / 8)/(ε / 8) :=
      Real.log_le_rpow_div (by linarith) (by positivity)
    have h2r2_sq:2*(r₂ : ℝ)≤ (r₂ : ℝ)^2:=by nlinarith
    have hpow1:(2*(r₂ : ℝ))^(ε / 8)≤ (r₂ : ℝ)^(ε / 4):=by
      have h:=Real.rpow_le_rpow (by linarith) h2r2_sq (by positivity:(0 : ℝ) ≤ ε / 8)
      rw [← Real.rpow_natCast (r₂ : ℝ) 2,← Real.rpow_mul (by linarith)] at h
      have hexp:((2 : ℕ) : ℝ)*(ε / 8) = ε / 4:=by push_cast; ring
      rwa [hexp] at h
    have hlog2:Real.log (2*(r₂ : ℝ))≤ (8 / ε)*(r₂ : ℝ)^(ε / 4):=by
      have h1:(2*(r₂ : ℝ))^(ε / 8)/(ε / 8)=(8 / ε)*(2*(r₂ : ℝ))^(ε / 8):=by
        field_simp [hε0.ne']
      rw [h1] at hlog1
      exact hlog1.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have hsq:=pow_le_pow_left₀ hlog2r2_pos.le hlog2 2
    rw [mul_pow,← Real.rpow_natCast ((r₂ : ℝ)^(ε / 4)) 2,← Real.rpow_mul (by linarith)] at hsq
    have hexp2 : ε / 4*((2 : ℕ) : ℝ) = ε / 2:=by push_cast; ring
    rw [hexp2] at hsq
    have hr2_le_prod:(r₂ : ℝ)^(ε / 2)≤ ((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2) :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
    calc (Real.log (2*(r₂ : ℝ)))^2
        ≤ (8 / ε)^2*(r₂ : ℝ)^(ε / 2):=hsq
      _ ≤ (8 / ε)^2*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2) :=
          mul_le_mul_of_nonneg_left hr2_le_prod (by positivity)
      _ =(64 / ε ^ 2)*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by ring
  have hcomb:=hlam_lo.trans_lt hlam_up
  have hpow_pos:0< ((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=Real.rpow_pos_of_pos (by positivity) _
  have hpow_sq:((r₁ : ℝ)*(r₂ : ℝ)) ^ ε = (((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))^2:=by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [hpow_sq] at hcomb
  have hden1:0< 8400000*Real.log (2*(r₂ : ℝ))*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by positivity
  have hden2:0< (((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2))^2:=sq_pos_of_pos hpow_pos
  have hcross:=(div_lt_div_iff₀ hden1 hden2).mp hcomb
  have hcancel :
      ((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2) <
        84000000*(ε / 100000)^2*(Real.log (2*(r₂ : ℝ)))^2:=by
    nlinarith
  have hfinal :
      84000000*(ε / 100000)^2*(Real.log (2*(r₂ : ℝ)))^2 ≤
        (5376000000/100000^2 : ℝ)*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by
    calc 84000000*(ε / 100000)^2*(Real.log (2*(r₂ : ℝ)))^2
        ≤ 84000000*(ε / 100000)^2*((64 / ε ^ 2)*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog_sq_bd (by positivity)
      _ =(5376000000/100000^2 : ℝ)*((r₁ : ℝ)*(r₂ : ℝ))^(ε / 2):=by
          field_simp [hε0.ne']; ring
  nlinarith
theorem q299 {ε : ℝ} (hε0:0 < ε) (hε : ε < 1/4) :
    ∃ ψ₁:q9,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive→ q13 χ → χ ≠ 1 →
        q9.of χ ≠ ψ₁ →
        (ε / 100000)/(q : ℝ) ^ ε ≤ (DirichletCharacter.LFunction χ 1).re:=by
  by_cases hex:∃ (q₀ : ℕ) (_ :NeZero q₀) (χ₀:DirichletCharacter ℂ q₀),
      χ₀.IsPrimitive∧q13 χ₀ ∧ χ₀≠1 ∧
      (DirichletCharacter.LFunction χ₀ 1).re< (ε / 100000)/(q₀ : ℝ) ^ ε
  · rcases hex with ⟨q₀,_,χ₀,hprim0,hreal0,hχ0ne,hlt0⟩
    refine ⟨q9.of χ₀,fun q _ χ hprim hreal hχne hne => ?_⟩
    by_contra hlt; push Not at hlt
    exact q274 hε0 hε hprim0 hprim hreal0 hreal
      hχ0ne hχne hne.symm ⟨hlt0,hlt⟩
  · push Not at hex
    refine ⟨q9.of (1:DirichletCharacter ℂ 1),fun q hne χ hprim hreal hχne _ => ?_⟩
    exact hex q hne χ hprim hreal hχne
private lemma q341 {ψ₁ ψ₂:q9} (heq : ψ₁ = ψ₂) :
    ψ₁.N = ψ₂.N∧∀ s : ℂ,DirichletCharacter.LFunction ψ₁.χ s=DirichletCharacter.LFunction ψ₂.χ s:=by
  subst heq
  exact ⟨rfl,fun _ =>rfl⟩
private lemma q324 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁:DirichletCharacter ℂ q₁} {χ₂:DirichletCharacter ℂ q₂}
    (hprim1 : χ₁.IsPrimitive) (hprim2 : χ₂.IsPrimitive)
    (heq:q9.of χ₁=q9.of χ₂) :
    q₁=q₂∧∀ s : ℂ,DirichletCharacter.LFunction χ₁ s=DirichletCharacter.LFunction χ₂ s:=by
  set ψ₁:q9:=⟨q₁,χ₁,hprim1⟩
  set ψ₂:q9:=⟨q₂,χ₂,hprim2⟩
  have hψ : ψ₁ = ψ₂:=by
    rw [← q9.q46 ψ₁,← q9.q46 ψ₂]
    exact heq
  exact q341 hψ
theorem q315 :
    ∀ ε : ℝ,0 < ε →
      ∃ C : ℝ,0< C ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive → χ ^ 2=1 → χ ≠ 1 →
          C/(q : ℝ) ^ ε ≤ (DirichletCharacter.LFunction χ 1).re:=by
  intro ε hε0
  set ε' : ℝ := min ε (1/8)
  have hε'0:0 < ε':=lt_min hε0 (by norm_num)
  have hε'lt : ε'< 1/4:=(min_le_right ε (1/8)).trans_lt (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left ε (1/8)
  obtain ⟨ψ₁,htat⟩ := q299 hε'0 hε'lt
  by_cases hψ : ψ₁.IsReal ∧ ψ₁.χ ≠ 1
  · have hpos1:0< (DirichletCharacter.LFunction ψ₁.χ 1).re :=
      (q67 ψ₁.χ hψ.2 hψ.1).1
    have hN1_pos:(0 : ℝ)< (ψ₁.N : ℝ):=Nat.cast_pos.mpr (NeZero.pos ψ₁.N)
    set v : ℝ := (DirichletCharacter.LFunction ψ₁.χ 1).re*(ψ₁.N : ℝ) ^ ε'
    have hv_pos:0< v:=mul_pos hpos1 (Real.rpow_pos_of_pos hN1_pos ε')
    set C : ℝ := min (ε'/100000) v
    have hC_pos:0< C:=lt_min (by positivity) hv_pos
    refine ⟨C,hC_pos,fun q _ χ hprim hsq hχne => ?_⟩
    have hreal:q13 χ := q188 hsq
    have hq1:(1 : ℝ)≤ (q : ℝ):=by exact_mod_cast NeZero.pos q
    have hpow_le:(q : ℝ) ^ ε'≤ (q : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hq1 hε'le
    by_cases hne:q9.of χ ≠ ψ₁
    · have h1:=htat q χ hprim hreal hχne hne
      calc C/(q : ℝ) ^ ε
          ≤ (ε'/100000)/(q : ℝ) ^ ε :=
            div_le_div_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ (ε'/100000)/(q : ℝ) ^ ε' :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hpow_le
        _ ≤ (DirichletCharacter.LFunction χ 1).re:=h1
    · push Not at hne
      have hof:q9.of χ = q9.of ψ₁.χ := by rwa [q9.q46 ψ₁]
      obtain ⟨hqeq,hLeq⟩ := q324 hprim ψ₁.prim hof
      calc C/(q : ℝ) ^ ε
          ≤ v/(q : ℝ) ^ ε :=
            div_le_div_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ v/(q : ℝ) ^ ε' :=
            div_le_div_of_nonneg_left hv_pos.le (Real.rpow_pos_of_pos (by linarith) _) hpow_le
        _ =(DirichletCharacter.LFunction ψ₁.χ 1).re:=by
            dsimp only [v]
            rw [hqeq,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hN1_pos ε').ne']
        _ =(DirichletCharacter.LFunction χ 1).re:=by rw [hLeq 1]
  · refine ⟨ε'/100000,by positivity,fun q _ χ hprim hsq hχne => ?_⟩
    have hreal:q13 χ := q188 hsq
    have hne:q9.of χ ≠ ψ₁:=by
      intro heq
      have hof:q9.of χ = q9.of ψ₁.χ := by rwa [q9.q46 ψ₁]
      set ψ : q9:=⟨q,χ,hprim⟩
      have hψeq : ψ = ψ₁:=by rw [← q9.q46 ψ]; exact heq
      subst hψeq
      exact hψ ⟨hreal,hχne⟩
    have hq1:(1 : ℝ)≤ (q : ℝ):=by exact_mod_cast NeZero.pos q
    have hpow_le:(q : ℝ) ^ ε'≤ (q : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hq1 hε'le
    calc (ε'/100000)/(q : ℝ) ^ ε
        ≤ (ε'/100000)/(q : ℝ) ^ ε' :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hpow_le
      _ ≤ (DirichletCharacter.LFunction χ 1).re:=htat q χ hprim hreal hχne hne
end q14.q206
end
noncomputable section
namespace OMA.q74
open Finset
private theorem q115 {s : ℕ} [NeZero s] {z:ZMod s} {a : ℤ}
    (h:(a:ZMod s)=z):jacobiSym (z.val : ℤ) s=jacobiSym a s:=by
  apply jacobiSym.mod_left'
  change (z.val : ℤ) ≡ a [ZMOD (s : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  simpa using h.symm
private def character (s : ℕ) [NeZero s]:DirichletCharacter ℂ s where
  toFun z:=(jacobiSym (z.val : ℤ) s : ℂ)
  map_one':=by
    rw [q115 (a:=1) (by simp),jacobiSym.one_left]
    norm_num
  map_mul' z w:=by
    have h:((((z.val : ℤ)*w.val : ℤ)):ZMod s)=z*w:=by simp
    rw [q115 h,jacobiSym.mul_left,Int.cast_mul]
  map_nonunit' z hz:=by
    have h:¬Nat.Coprime z.val s:=by
      intro hc
      exact hz (by simpa using (ZMod.isUnit_iff_coprime z.val s).mpr hc)
    have hj:jacobiSym (z.val : ℤ) s=0:=jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast]; exact h)
    change (jacobiSym (z.val : ℤ) s : ℂ)=0
    rw [hj]
    norm_num
private theorem q223 {s : ℕ} [NeZero s] (n : ℕ) :
    character s (n:ZMod s)=(jacobiSym (n : ℤ) s : ℂ):=by
  change (jacobiSym ((n:ZMod s).val : ℤ) s : ℂ)=_
  rw [q115 (a:=(n : ℤ)) (by simp)]
private theorem q408 {s : ℕ} [NeZero s]:character s^2=1:=by
  ext u
  rw [MulChar.pow_apply_coe,MulChar.one_apply u.isUnit]
  have cop:Nat.Coprime (u:ZMod s).val s:=(ZMod.isUnit_iff_coprime _ _).mp (by simpa using u.isUnit)
  have hn:=jacobiSym.ne_zero (a:=((u:ZMod s).val : ℤ)) (b:=s) (by rw [Int.gcd_natCast_natCast]; exact cop.gcd_eq_one)
  change ((jacobiSym ((u:ZMod s).val : ℤ) s : ℂ))^2=1
  rcases jacobiSym.trichotomy ((u:ZMod s).val : ℤ) s with h | h | h
  · contradiction
  · rw [h]; norm_num
  · rw [h]; norm_num
private theorem q409 {s : ℕ} [NeZero s] (hs:s%4=3):character s≠1:=by
  intro he
  have h:=congrArg (fun χ : DirichletCharacter ℂ s => χ (-1)) he
  rw [MulChar.one_apply isUnit_one.neg] at h
  change (jacobiSym ((-1:ZMod s).val : ℤ) s : ℂ)=1 at h
  rw [q115 (a:=(-1 : ℤ)) (by simp),jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    show (s:ZMod 4)=3 from (ZMod.natCast_eq_natCast_iff s 3 4).mpr hs] at h
  have hc:ZMod.χ₄ (3:ZMod 4) = -1:=by decide
  rw [hc] at h
  norm_num at h
private lemma q309 {p : ℕ} [Fact p.Prime] (hp2:p≠2) :
    ∃ r:ZMod p,r≠0∧¬ IsSquare r:=by
  have hp:p.Prime:=Fact.out
  let sqMap:(ZMod p)ˣ → (ZMod p)ˣ := fun u=>u^2
  have hnot_inj:¬ Function.Injective sqMap:=by
    intro hinj
    have h1:(1:(ZMod p)ˣ) = -1:=hinj (by simp [sqMap])
    have hv:(1:ZMod p) = -1:=congrArg Units.val h1
    have h20:((2 : ℕ):ZMod p)=0:=by push_cast; linear_combination hv
    have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
  have hnot_surj:¬ Function.Surjective sqMap :=
    mt (Finite.injective_iff_surjective (f:=sqMap)).mpr hnot_inj
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨u,hu⟩ := hnot_surj
  refine ⟨(u:ZMod p),u.ne_zero,?_⟩
  rintro ⟨x,hx⟩
  have hx_ne:x≠0:=fun h0=>u.ne_zero (by rw [hx,h0,mul_zero])
  exact hu (isUnit_iff_ne_zero.mpr hx_ne).unit (Units.ext (by simp [sqMap,sq,hx]))
private theorem q290 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hw:∀ p : ℕ,p.Prime→ p∣q →
      ∃ u:(ZMod q)ˣ,(ZMod.cast (u:ZMod q):ZMod (q/p))=1 ∧ χ (u:ZMod q)≠1) :
    χ.IsPrimitive:=by
  show χ.conductor=q
  apply Nat.dvd_antisymm χ.conductor_dvd_level
  by_contra hnot
  have hk_dvd : χ.conductor∣q := χ.conductor_dvd_level
  have hq_pos:0< q:=NeZero.pos q
  have hk_pos:0 < χ.conductor:=Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hk_lt : χ.conductor< q:=lt_of_le_of_ne (Nat.le_of_dvd hq_pos hk_dvd)
    (by rintro h; exact hnot (by rw [h]))
  have hquot_gt1:1< q / χ.conductor:=by
    have hmul : χ.conductor*(q / χ.conductor)=q:=Nat.mul_div_cancel' hk_dvd
    nlinarith
  set p:=(q / χ.conductor).minFac
  have hp:p.Prime:=Nat.minFac_prime (by omega)
  have hp_dvd_quot:p∣q / χ.conductor:=Nat.minFac_dvd _
  have hp_dvd_q:p∣q:=dvd_trans hp_dvd_quot (Nat.div_dvd_of_dvd hk_dvd)
  have hk_dvd_qp : χ.conductor∣q/p:=by
    obtain ⟨t,ht⟩ := hp_dvd_quot
    refine ⟨t,?_⟩
    have hmul1 : χ.conductor*(p*t)=q:=by rw [← ht,Nat.mul_div_cancel' hk_dvd]
    have hmul2:p*(q/p)=q:=Nat.mul_div_cancel' hp_dvd_q
    have:p*(χ.conductor*t)=p*(q/p):=by linarith
    exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
  obtain ⟨u,hu_mod,hu_ne⟩ := hw p hp hp_dvd_q
  obtain ⟨hdvd_c,ψ,hψ⟩ := χ.factorsThrough_conductor
  have hcast_k:ZMod.cast (u:ZMod q)=(1:ZMod χ.conductor):=by
    have hqp_dvd:q/p∣q:=Nat.div_dvd_of_dvd hp_dvd_q
    have hcomp:(ZMod.castHom hk_dvd_qp (ZMod χ.conductor)).comp
        (ZMod.castHom hqp_dvd (ZMod (q/p)))=ZMod.castHom hk_dvd (ZMod χ.conductor) :=
      ZMod.castHom_comp hk_dvd_qp hqp_dvd
    have h1:=congrArg (fun f=>f (u:ZMod q)) hcomp
    simp only [RingHom.comp_apply,ZMod.castHom_apply] at h1
    rw [← h1,hu_mod]
    change ZMod.castHom hk_dvd_qp (ZMod χ.conductor) 1=1
    exact map_one _
  have hval : χ (u:ZMod q)=1:=by
    rw [hψ,DirichletCharacter.changeLevel_def,MulChar.ofUnitHom_coe]
    change ψ ((ZMod.unitsMap hdvd_c u:(ZMod χ.conductor)ˣ):ZMod χ.conductor)=1
    have hv:((ZMod.unitsMap hdvd_c u:(ZMod χ.conductor)ˣ):ZMod χ.conductor)=1:=hcast_k
    rw [hv,map_one]
  exact hu_ne hval
private theorem q367 {s : ℕ} [NeZero s] (sqfree:Squarefree s) (odd:Odd s) :
    (character s).IsPrimitive:=by
  apply q290
  intro p hp hps
  let M:=s/p
  have hprod:p*M=s:=Nat.mul_div_cancel' hps
  have cop:Nat.Coprime p M:=hp.coprime_iff_not_dvd.mpr fun h =>
    hp.not_isUnit (sqfree p (hprod ▸ Nat.mul_dvd_mul_left p h))
  have:NeZero M:=⟨by intro hm; rw [hm,mul_zero] at hprod; exact NeZero.ne s hprod.symm⟩
  have hodd:p≠2:=by
    rintro rfl
    have h:=Nat.odd_iff.mp odd
    omega
  letI:Fact p.Prime:=⟨hp⟩
  obtain ⟨r,hr,hnonsq⟩ := q309 hodd
  obtain ⟨n,np,nM⟩ := Nat.chineseRemainder cop r.val 1
  have ep:(n:ZMod p)=r:=by
    simpa using (ZMod.natCast_eq_natCast_iff n r.val p).mpr np
  have eM:(n:ZMod M)=1:=by
    simpa using (ZMod.natCast_eq_natCast_iff n 1 M).mpr nM
  have un:IsUnit (n:ZMod s):=by
    rw [ZMod.isUnit_iff_coprime,← hprod]
    exact ((ZMod.isUnit_iff_coprime _ _).mp (ep ▸ isUnit_iff_ne_zero.mpr hr)).mul_right
      ((ZMod.isUnit_iff_coprime _ _).mp (eM ▸ isUnit_one))
  refine ⟨un.unit,?_,?_⟩
  · rw [IsUnit.unit_spec,ZMod.cast_natCast (Nat.div_dvd_of_dvd hps)]; exact eM
  · rw [IsUnit.unit_spec,q223]
    have h1:jacobiSym (n : ℤ) M=1:=by
      rw [jacobiSym.mod_left' (show (n:ℤ) ≡ 1 [ZMOD (M : ℤ)] by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact eM),jacobiSym.one_left]
    have hn:jacobiSym (n : ℤ) p = -1:=by
      rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
      simpa only [Int.cast_natCast,ep] using hnonsq
    rw [← hprod,jacobiSym.mul_right,h1,hn]
    norm_num
end OMA.q74
end
open Filter Finset Real
open scoped Topology
private theorem q243:OMA.q77.H1:=by
  obtain ⟨C,hC,lower⟩ := q14.q206.q315 (1/8) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro s hs sqfree mod8
  letI:NeZero s:=⟨hs.ne'⟩
  let χ := OMA.q74.character s
  have hn : χ ≠ 1:=OMA.q74.q409 (by omega)
  have hp : χ.IsPrimitive:=OMA.q74.q367 sqfree (Nat.odd_iff.mpr (by omega))
  have b:=lower s χ hp OMA.q74.q408 hn
  refine ⟨(DirichletCharacter.LFunction χ 1).re,?_,?_⟩
  · have lim:=Complex.continuous_re.continuousAt.tendsto.comp
        (q14.q98.q302 hn)
    refine lim.congr fun N => ?_
    simp only [Function.comp_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [show χ (n:ZMod s)=(jacobiSym (n : ℤ) s : ℂ) from OMA.q74.q223 n]
    rw [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  · simpa only [Real.rpow_neg (Nat.cast_nonneg s),← div_eq_mul_inv] using b
end
section
section
namespace CN1.q52
open NumberField Module Polynomial
def disc (m : ℕ) : ℕ := if m%4=3 then m else 4*m
variable {K:Type*} [Field K] [NumberField K]
noncomputable def omega (m : ℕ) (α : K):K:=if m%4=3 then (1 + α)/2 else α
lemma q129 {m : ℕ} (h:m%4=3):disc m=m:=by simp [disc,h]
lemma q79 {m : ℕ} (h:m%4≠3):disc m=4*m:=by simp [disc,h]
lemma squarefree_not_four_dvd {m : ℕ} (hm:Squarefree m):¬ 4∣m:=fun h↦by
  have:=Nat.isUnit_iff.mp (hm 2 (by simpa using h))
  omega
lemma squarefree_mod_four_ne_zero {m : ℕ} (hm:Squarefree m):m%4≠0 :=
  fun h↦squarefree_not_four_dvd hm (Nat.dvd_of_mod_eq_zero h)
section FieldModel
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K))
include hα in
lemma alpha_ne_zero (hm:m≠0) : α ≠ 0:=by
  rintro rfl
  have h:(m:K)=0:=by rw [← neg_eq_zero,← hα]; simp
  exact hm (by exact_mod_cast h)
include hα in
lemma linearIndependent_one_alpha (hm:m≠0):LinearIndependent ℚ ![(1:K),α]:=by
  rw [linearIndependent_fin2]
  refine ⟨by simpa using alpha_ne_zero hα hm,fun a ha ↦ ?_⟩
  change a • α = 1 at ha
  have h2:((a:K))^2 * α ^ 2=1:=by rw [← mul_pow,← Rat.smul_def,ha,one_pow]
  rw [hα] at h2
  have h3:((a^2*(-(m : ℚ)) : ℚ):K)=((1 : ℚ):K):=by push_cast; exact h2
  have h4:a^2*(-(m : ℚ))=1:=Rat.cast_injective h3
  have h5:(0 : ℚ)≤ a^2:=sq_nonneg a
  have h6:(0 : ℚ)≤ m:=Nat.cast_nonneg m
  nlinarith
variable (hK:finrank ℚ K=2) (hm:m≠0)
include hα hK hm
noncomputable def qBasis:Basis (Fin 2) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_alpha hα hm) (by simp [hK])
lemma qBasis_zero:qBasis hα hK hm 0=1:=by simp [qBasis]
lemma qBasis_one:qBasis hα hK hm 1 = α := by simp [qBasis]
lemma qBasis_repr (x:K) (c:Fin 2 → ℚ) (h:x=(c 0:K)+(c 1:K) * α) :
    (qBasis hα hK hm).repr x=c:=by
  conv_rhs=>rw [← (qBasis hα hK hm).repr_sum_self c]
  congr 1
  rw [h,Fin.sum_univ_two,qBasis_zero,qBasis_one,Rat.smul_def,Rat.smul_def,mul_one]
theorem exists_rat_add_rat_mul_alpha (x:K):∃ a b : ℚ,x=(a:K)+(b:K) * α := by
  refine ⟨(qBasis hα hK hm).repr x 0,(qBasis hα hK hm).repr x 1,?_⟩
  conv_lhs=>rw [← (qBasis hα hK hm).sum_repr x]
  rw [Fin.sum_univ_two,qBasis_zero,qBasis_one,Rat.smul_def,Rat.smul_def,mul_one]
lemma leftMulMatrix_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.leftMulMatrix (qBasis hα hK hm) ((a:K)+(b:K) * α) =
      !![a,-(m : ℚ)*b; b,a]:=by
  set B:=qBasis hα hK hm with hB
  have h0:B.repr (((a:K)+(b:K) * α)*B 0) = ![a,b]:=by
    rw [hB,qBasis_zero,mul_one]
    exact qBasis_repr hα hK hm _ _ (by simp)
  have h1:B.repr (((a:K)+(b:K) * α)*B 1) = ![-(m : ℚ)*b,a]:=by
    rw [hB,qBasis_one]
    refine qBasis_repr hα hK hm _ _ ?_
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    push_cast
    linear_combination (b:K)*hα
  ext i j
  fin_cases i<;>fin_cases j<;>simp [Algebra.leftMulMatrix_eq_repr_mul,h0,h1]
theorem trace_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.trace ℚ K ((a:K)+(b:K) * α)=2*a:=by
  rw [Algebra.trace_eq_matrix_trace (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm,Matrix.trace_fin_two_of]
  ring
theorem norm_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+(b:K) * α)=a^2+m*b^2:=by
  rw [Algebra.norm_eq_matrix_det (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm,Matrix.det_fin_two_of]
  ring
end FieldModel
section RingOfIntegers
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K))
include hα in
theorem omega_isIntegral:IsIntegral ℤ (omega m α):=by
  unfold omega
  split_ifs with h3
  · obtain ⟨c,hc⟩ : (4 : ℤ)∣(m : ℤ)+1:=by omega
    refine ⟨X^2-X+C c,by monicity!,?_⟩
    have hcK:(c:K)*4=(m:K)+1:=by exact_mod_cast (by linarith:(c : ℤ)*4=m+1)
    simp only [eval₂_add,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    linear_combination (1/4:K)*hα + (1/4:K)*hcK
  · exact IsIntegral.of_pow two_pos (hα ▸ (isIntegral_natCast m).neg)
lemma exists_int_eq_two_mul_of_sq {m : ℕ} (hm:Squarefree m) {b : ℚ} {k : ℤ}
    (h:(m : ℚ)*(2*b)^2=k):∃ v : ℤ,(v : ℚ)=2*b:=by
  have hm0:(m : ℚ)≠0:=by exact_mod_cast hm.ne_zero
  have hint:IsIntegral ℤ ((m : ℚ)*(2*b)):=by
    refine IsIntegral.of_pow two_pos ?_
    have:((m : ℚ)*(2*b))^2=((m*k : ℤ) : ℚ):=by
      push_cast; rw [← h]; ring
    rw [this]; exact isIntegral_intCast _
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  simp only [algebraMap_int_eq,Int.coe_castRingHom] at hw
  have hw2:w^2=m*k:=by
    have:((w^2 : ℤ) : ℚ)=((m*k : ℤ) : ℚ):=by
      push_cast; rw [hw]; linear_combination (m : ℚ)*h
    exact_mod_cast this
  have hdvd:(m : ℤ)∣w :=
    ((Int.squarefree_natCast.mpr hm).dvd_pow_iff_dvd two_ne_zero).mp ⟨k,hw2⟩
  obtain ⟨v,hv⟩ := hdvd
  refine ⟨v,mul_left_cancel₀ hm0 ?_⟩
  rw [← hw,hv]; push_cast; ring
lemma zmod_four_three (t v:ZMod 4) (h:t^2+3*v^2=0):2*(t-v)=0:=by
  revert t v; decide
lemma zmod_four_one (t v:ZMod 4) (h:t^2+v^2=0):2*t=0∧2*v=0:=by
  revert t v; decide
lemma zmod_four_two (t v:ZMod 4) (h:t^2+2*v^2=0):2*t=0∧2*v=0:=by
  revert t v; decide
variable (hK:finrank ℚ K=2) (hm:Squarefree m)
include hα hK hm in
theorem exists_int_add_int_mul_omega_of_isIntegral {x:K} (hx:IsIntegral ℤ x) :
    ∃ u v : ℤ,x=(u:K)+(v:K)*omega m α := by
  have hm0:=hm.ne_zero
  obtain ⟨a,b,rfl⟩ := exists_rat_add_rat_mul_alpha hα hK hm0 x
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (K := ℚ) hx)
  rw [trace_rat_add_rat_mul_alpha hα hK hm0] at ht
  rw [norm_rat_add_rat_mul_alpha hα hK hm0] at hn
  simp only [algebraMap_int_eq,Int.coe_castRingHom] at ht hn
  obtain ⟨v,hv⟩ := exists_int_eq_two_mul_of_sq hm (b:=b) (k:=4*n-t^2)
    (by push_cast; rw [hn,ht]; ring)
  have h4:(4 : ℤ)∣t^2+m*v^2:=by
    refine ⟨n,?_⟩
    have:((t^2+m*v^2 : ℤ) : ℚ)=((4*n : ℤ) : ℚ):=by
      push_cast; rw [hv,ht,hn]; ring
    exact_mod_cast this
  have h4':=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
  push_cast at h4'
  have ht':(t:K)=2*(a:K):=by exact_mod_cast congrArg (Rat.cast (K:=K)) ht
  have hv':(v:K)=2*(b:K):=by exact_mod_cast congrArg (Rat.cast (K:=K)) hv
  unfold omega
  split_ifs with h3
  · have hm4:((m : ℕ):ZMod 4)=3:=by
      rw [← ZMod.natCast_mod,h3]; rfl
    rw [hm4] at h4'
    have key:=zmod_four_three _ _ h4'
    have h2:(2 : ℤ)∣t-v:=by
      have:((2*(t-v) : ℤ):ZMod 4)=0:=by push_cast; exact key
      have:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
      omega
    obtain ⟨u,hu⟩ := h2
    refine ⟨u,v,?_⟩
    have hu':(t:K)-(v:K)=2*(u:K):=by exact_mod_cast hu
    linear_combination (-1/2:K)*ht'+(-α / 2)*hv'+(1/2:K)*hu'
  · have h12:m%4=1∨m%4=2:=by have:=squarefree_mod_four_ne_zero hm; omega
    have h2:(2 : ℤ)∣t∧(2 : ℤ)∣v:=by
      have key:2*(t:ZMod 4)=0∧2*(v:ZMod 4)=0:=by
        rcases h12 with h1 | h1
        · have hm4:((m : ℕ):ZMod 4)=1:=by rw [← ZMod.natCast_mod,h1]; rfl
          rw [hm4,one_mul] at h4'
          exact zmod_four_one _ _ h4'
        · have hm4:((m : ℕ):ZMod 4)=2:=by rw [← ZMod.natCast_mod,h1]; rfl
          rw [hm4] at h4'
          exact zmod_four_two _ _ h4'
      constructor
      · have:((2*t : ℤ):ZMod 4)=0:=by push_cast; exact key.1
        have:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
      · have:((2*v : ℤ):ZMod 4)=0:=by push_cast; exact key.2
        have:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
    obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := h2
    refine ⟨u,w,?_⟩
    have hu':(t:K)=2*(u:K):=by exact_mod_cast hu
    have hw':(v:K)=2*(w:K):=by exact_mod_cast hw
    linear_combination (-1/2:K)*ht'+(-α / 2)*hv'+(1/2:K)*hu'+(α / 2)*hw'
noncomputable def omegaInt : 𝓞 K:=⟨omega m α,omega_isIntegral hα⟩
lemma coe_omegaInt:(omegaInt hα : K)=omega m α := rfl
lemma coe_int_add_int_mul_omegaInt (u v : ℤ) :
    (((u : 𝓞 K)+(v : 𝓞 K)*omegaInt hα : 𝓞 K):K)=(u:K)+(v:K)*omega m α := by
  rw [RingOfIntegers.coe_eq_algebraMap]; simp [coe_omegaInt]
include hα hK hm in
theorem exists_int_add_int_mul_omegaInt (z : 𝓞 K) :
    ∃ u v : ℤ,z=(u : 𝓞 K)+(v : 𝓞 K)*omegaInt hα := by
  obtain ⟨u,v,h⟩ := exists_int_add_int_mul_omega_of_isIntegral hα hK hm z.isIntegral_coe
  exact ⟨u,v,RingOfIntegers.ext (by rw [coe_int_add_int_mul_omegaInt]; exact h)⟩
end RingOfIntegers
section NormForm
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K)) (hK:finrank ℚ K=2) (hm0:m≠0)
end NormForm
section Units
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K)) (hK:finrank ℚ K=2) (hm:Squarefree m)
end Units
end CN1.q52
end
section
namespace CN1.q52
open ZMod
open DirichletCharacter (changeLevel changeLevel_eq_cast_of_dvd changeLevel_eq_cast_of_dvd')
section JacobiChar
lemma q143 (n : ℕ) [NeZero n] (a:ZMod n) (k : ℤ) (hk:(k:ZMod n)=a) :
    jacobiSym a.val n=jacobiSym k n:=by
  apply jacobiSym.mod_left'
  rw [← ZMod.intCast_eq_intCast_iff']
  simp [hk]
noncomputable def q72 (n : ℕ) [NeZero n]:DirichletCharacter ℂ n where
  toFun a:=(jacobiSym a.val n : ℂ)
  map_one':=by
    show (jacobiSym (1:ZMod n).val n : ℂ)=1
    rw [q143 n 1 1 (by simp),jacobiSym.one_left]; simp
  map_mul' a b:=by
    show (jacobiSym (a*b).val n : ℂ)=(jacobiSym a.val n : ℂ)*(jacobiSym b.val n : ℂ)
    rw [q143 n (a*b) (a.val*b.val) (by simp),jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' a ha:=by
    show (jacobiSym a.val n : ℂ)=0
    have hc:¬ Nat.Coprime a.val n:=by
      rwa [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    have:jacobiSym a.val n=0:=by
      rw [jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast]
      exact hc
    rw [this]; simp
lemma q213 (n : ℕ) [NeZero n] (a:ZMod n) :
    q72 n a=(jacobiSym a.val n : ℂ):=rfl
theorem q140 (n : ℕ) [NeZero n] (k : ℤ) :
    q72 n (k:ZMod n)=(jacobiSym k n : ℂ):=by
  rw [q213,q143 n _ k rfl]
theorem q130 (n : ℕ) [NeZero n]:(q72 n).IsQuadratic:=by
  intro a
  rw [q213]
  rcases jacobiSym.trichotomy a.val n with h | h | h<;>rw [h]<;>norm_num
end JacobiChar
noncomputable def chi4:DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)
noncomputable def q266:DirichletCharacter ℂ 8 := χ₈.ringHomComp (Int.castRingHom ℂ)
noncomputable def q265:DirichletCharacter ℂ 8 := χ₈'.ringHomComp (Int.castRingHom ℂ)
lemma q430 (a:ZMod 4):chi4 a=(χ₄ a : ℂ):=rfl
lemma q381:chi4.IsQuadratic:=isQuadratic_χ₄.comp _
lemma q382:q266.IsQuadratic:=isQuadratic_χ₈.comp _
lemma q376:q265.IsQuadratic:=isQuadratic_χ₈'.comp _
section Quadratic
variable {R:Type*} [CommRing R]
lemma q80 {n N : ℕ} (h:n∣N) {ψ : DirichletCharacter R n}
    (hψ : ψ.IsQuadratic):(changeLevel h ψ).IsQuadratic:=by
  intro a
  by_cases ha:IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    rw [changeLevel_eq_cast_of_dvd]
    exact hψ _
  · left; exact MulChar.map_nonunit _ ha
lemma q215 {M:Type*} [CommMonoid M] {χ ψ : MulChar M R}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic):(χ * ψ).IsQuadratic:=by
  intro a
  rw [MulChar.mul_apply]
  rcases hχ a with h | h | h<;>rcases hψ a with h' | h' | h'<;>simp [h,h']
lemma q387 {M:Type*} [CommMonoid M] [Nontrivial R] :
    (1:MulChar M R).IsQuadratic:=by
  intro a
  by_cases ha:IsUnit a
  · right; left; exact MulChar.one_apply ha
  · left; exact MulChar.map_nonunit _ ha
end Quadratic
section Kronecker
variable {m : ℕ}
lemma q399 (h3:m%4≠3):4∣disc m:=by
  rw [q79 h3]; exact dvd_mul_right 4 m
lemma q453 (h3:m%4≠3):m∣disc m:=by
  rw [q79 h3]; exact dvd_mul_left m 4
lemma q393 (h3:m%4≠3) (h2:m%2=0):8∣disc m:=by
  rw [q79 h3]; exact ⟨m/2,by omega⟩
lemma q400 (h3:m%4≠3) (h2:m%2=0):m/2∣disc m:=by
  rw [q79 h3]; exact ⟨8,by omega⟩
noncomputable def kroneckerChar (m : ℕ):DirichletCharacter ℂ (disc m) :=
  if h0:m=0 then 1
  else if h3:m%4=3 then
    changeLevel (dvd_of_eq (q129 h3).symm) (@q72 m ⟨h0⟩)
  else if h2:m%2=1 then
    changeLevel (q399 h3) chi4*changeLevel (q453 h3) (@q72 m ⟨h0⟩)
  else
    changeLevel (q393 h3 (by omega)) (if m/2%4=1 then q265 else q266) *
      changeLevel (q400 h3 (by omega)) (@q72 (m/2) ⟨by omega⟩)
theorem q118 (h3:m%4=3) {a : ℤ}
    (ha:IsCoprime a (disc m)):kroneckerChar m (a:ZMod (disc m))=(jacobiSym a m : ℂ):=by
  have h0:m≠0:=by omega
  simp only [kroneckerChar,h0,h3,↓reduceDIte]
  rw [changeLevel_eq_cast_of_dvd' _ _ ha,q140]
theorem q291 (h1:m%4=1) {a : ℤ}
    (ha:IsCoprime a (disc m)) :
    kroneckerChar m (a:ZMod (disc m))=(χ₄ a : ℂ)*(jacobiSym a m : ℂ):=by
  have h0:m≠0:=by omega
  have h3:m%4≠3:=by omega
  have h2:m%2=1:=by omega
  simp only [kroneckerChar,h0,h3,h2,↓reduceDIte]
  rw [MulChar.mul_apply,changeLevel_eq_cast_of_dvd' _ _ ha,changeLevel_eq_cast_of_dvd' _ _ ha,
    q140,q430]
theorem q292 (h2:m%4=2) {a : ℤ}
    (ha:IsCoprime a (disc m)) :
    kroneckerChar m (a:ZMod (disc m)) =
      (if m/2%4=1 then (χ₈' a : ℂ) else (χ₈ a : ℂ))*(jacobiSym a (m/2) : ℂ):=by
  have h0:m≠0:=by omega
  have h3:m%4≠3:=by omega
  have h2':¬ m%2=1:=by omega
  simp only [kroneckerChar,h0,h3,h2',↓reduceDIte]
  rw [MulChar.mul_apply,changeLevel_eq_cast_of_dvd' _ _ ha,changeLevel_eq_cast_of_dvd' _ _ ha,
    q140]
  split_ifs<;>rfl
theorem q335 (m : ℕ):(kroneckerChar m).IsQuadratic:=by
  by_cases h0:m=0
  · simp only [kroneckerChar,h0,↓reduceDIte]
    exact q387
  have:NeZero m:=⟨h0⟩
  by_cases h3:m%4=3
  · simp only [kroneckerChar,h0,h3,↓reduceDIte]
    exact q80 _ (q130 m)
  by_cases h2:m%2=1
  · simp only [kroneckerChar,h0,h3,h2,↓reduceDIte]
    exact q215 (q80 _ q381)
      (q80 _ (q130 m))
  · have:NeZero (m/2):=⟨by omega⟩
    simp only [kroneckerChar,h0,h3,h2,↓reduceDIte]
    refine q215 (q80 _ ?_)
      (q80 _ (q130 (m/2)))
    split_ifs
    · exact q376
    · exact q382
lemma q336 (hm:Squarefree m):m%4=1∨m%4=2∨m%4=3:=by
  have:=squarefree_mod_four_ne_zero hm; omega
section Values
variable {p : ℕ} [hp:Fact p.Prime]
lemma q273 (h3:m%4=3) (hp2:p≠2) :
    jacobiSym p m=legendreSym p (-(m : ℤ)):=by
  have hpodd:p%2=1:=Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  rw [legendreSym.at_neg hp2,jacobiSym.legendreSym.to_jacobiSym]
  rcases Nat.odd_mod_four_iff.mp hpodd with h1 | h1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega)),
      χ₄_nat_one_mod_four h1,one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h1 h3,χ₄_nat_three_mod_four h1,
      neg_one_mul]
lemma q267 (h1:m%4=1) (hp2:p≠2) :
    χ₄ p*jacobiSym p m=legendreSym p (-(m : ℤ)):=by
  have hpodd:_root_.Odd p:=hp.out.odd_of_ne_two hp2
  rw [legendreSym.at_neg hp2,jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' hpodd h1]
lemma q268 (h2:m%4=2) (hp2:p≠2) :
    (if m/2%4=1 then χ₈' p else χ₈ p)*jacobiSym p (m/2)=legendreSym p (-(m : ℤ)):=by
  have hpodd:p%2=1:=Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hm:(m : ℤ)=2*((m/2 : ℕ) : ℤ):=by push_cast; omega
  have hm'odd:_root_.Odd (m/2):=Nat.odd_iff.mpr (by omega)
  rw [hm,neg_mul_eq_neg_mul,legendreSym.mul,legendreSym.at_neg_two hp2,
    jacobiSym.legendreSym.to_jacobiSym]
  have hm':m/2%4=1∨m/2%4=3:=by omega
  rcases hm' with h | h
  · rw [if_pos h,jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hpodd) h]
  · rw [if_neg (by omega)]
    have h8 : χ₈' (p:ZMod 8) = χ₄ (p:ZMod 4) * χ₈ (p:ZMod 8):=by
      have := χ₈'_int_eq_χ₄_mul_χ₈ (p : ℤ)
      simpa using this
    rw [h8]
    rcases Nat.odd_mod_four_iff.mp hpodd with h1 | h1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hm'odd,χ₄_nat_one_mod_four h1,one_mul]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h1 h,χ₄_nat_three_mod_four h1]
      ring
theorem q293 (hm:Squarefree m) (hp2:p≠2)
    (hpd:¬ p∣disc m) :
    kroneckerChar m (p:ZMod (disc m))=(legendreSym p (-(m : ℤ)) : ℂ):=by
  have hcop:IsCoprime (p : ℤ) (disc m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpd)
  rw [← Int.cast_natCast (R:=ZMod (disc m))]
  rcases q336 hm with h1 | h2 | h3
  · rw [q291 h1 hcop,
      ← q267 h1 hp2]
    push_cast
    try rfl
  · rw [q292 h2 hcop,
      ← q268 h2 hp2]
    split_ifs<;>push_cast<;>try rfl
  · rw [q118 h3 hcop,
      ← q273 h3 hp2]
theorem q348 (h3:m%4=3) :
    kroneckerChar m (2:ZMod (disc m))=(χ₈ (m:ZMod 8) : ℂ):=by
  have hodd:_root_.Odd m:=Nat.odd_iff.mpr (by omega)
  have hcop:IsCoprime (2 : ℤ) (disc m : ℤ):=by
    rw [q129 h3]
    have:IsCoprime ((2 : ℕ) : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd)
    exact_mod_cast this
  have hcast:(2:ZMod (disc m))=((2 : ℤ):ZMod (disc m)):=by simp
  rw [hcast,q118 h3 hcop,jacobiSym.at_two hodd]
lemma q294 (hpd:¬ p∣disc m):(-(m:ZMod p))≠0:=by
  rw [neg_ne_zero,Ne,ZMod.natCast_eq_zero_iff]
  intro h
  refine hpd (h.trans ?_)
  unfold disc; split_ifs
  · exact dvd_rfl
  · exact dvd_mul_left m 4
theorem q288 (hm:Squarefree m) (hp2:p≠2)
    (hpd:¬ p∣disc m) :
    kroneckerChar m (p:ZMod (disc m))=1↔IsSquare (-(m:ZMod p)):=by
  rw [q293 hm hp2 hpd]
  have hne:((-(m : ℤ) : ℤ):ZMod p)≠0:=by
    push_cast; exact q294 hpd
  have:=legendreSym.eq_one_iff p hne
  push_cast at this
  rw [← this]
  norm_cast
end Values
end Kronecker
end CN1.q52
end
section
namespace CN1.q52
open NumberField Polynomial Ideal
def q19 (m : ℕ) : ℤ := if m%4=3 then -1 else 0
def q25 (m : ℕ) : ℤ := if m%4=3 then ((m+1)/4 : ℕ) else m
theorem q337 (m : ℕ):q19 m^2-4*q25 m = -(disc m : ℤ):=by
  unfold q19 q25 disc
  split_ifs with h3
  · obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
    have hc':((m+1)/4 : ℕ)=c:=by omega
    rw [hc']
    have:(m : ℤ)+1=4*c:=by exact_mod_cast hc
    linear_combination this
  · push_cast; ring
section Setup
variable {K:Type*} [Field K] [NumberField K] {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K))
  (hK:Module.finrank ℚ K=2) (hm:Squarefree m)
include hα hK hm in
theorem q354:Algebra.adjoin ℤ {omegaInt hα} = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨u,v,rfl⟩ := exists_int_add_int_mul_omegaInt hα hK hm z
  exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ u)
    (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ v) (Algebra.self_mem_adjoin_singleton ℤ _))
include hα hK hm in
theorem q342:RingOfIntegers.exponent (omegaInt hα)=1 :=
  RingOfIntegers.exponent_eq_one_iff.mpr (q354 hα hK hm)
include hα hK hm in
theorem q60 (p : ℕ) [hp:Fact p.Prime] :
    ¬ p∣RingOfIntegers.exponent (omegaInt hα):=by
  rw [q342 hα hK hm]; exact hp.out.not_dvd_one
include hα in
theorem q377 (hm0:m≠0) :
    minpoly ℚ (omega m α)=X^2+C (q19 m : ℚ)*X+C (q25 m : ℚ):=by
  have hmpos:(0 : ℚ)< m:=by exact_mod_cast Nat.pos_of_ne_zero hm0
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg:(X^2+C (q19 m : ℚ)*X+C (q25 m : ℚ)).natDegree=2:=by
        compute_degree!
      rw [hdeg]; decide
    · intro x hx
      rw [IsRoot.def,eval_add,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C] at hx
      unfold q19 q25 at hx
      split_ifs at hx with h3
      · obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
        have hc':((m+1)/4 : ℕ)=c:=by omega
        rw [hc'] at hx
        push_cast at hx
        have hcq:(m : ℚ)+1=4*c:=by exact_mod_cast hc
        nlinarith [sq_nonneg (2*x-1)]
      · push_cast at hx
        nlinarith [sq_nonneg x]
  · rw [map_add,map_add,map_mul,map_pow,aeval_X,aeval_C,aeval_C,eq_ratCast,eq_ratCast]
    unfold omega q19 q25
    split_ifs with h3
    · obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
      have hc':((m+1)/4 : ℕ)=c:=by omega
      rw [hc']
      push_cast
      have hcK:(m:K)+1=4*c:=by exact_mod_cast hc
      linear_combination (1/4:K)*hα + (-1/4:K)*hcK
    · push_cast
      linear_combination hα
  · monicity!
include hα in
theorem q361 (hm0:m≠0) :
    minpoly ℤ (omegaInt hα)=X^2+C (q19 m)*X+C (q25 m):=by
  rw [← RingOfIntegers.minpoly_coe,coe_omegaInt]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← algebraMap_int_eq,← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (omega_isIntegral hα),
    q377 hα hm0]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
section Prime
variable (p : ℕ) [hp:Fact p.Prime]
include hα in
theorem q134 (hm0:m≠0) :
    (minpoly ℤ (omegaInt hα)).map (Int.castRingHom (ZMod p)) =
      X^2+C (q19 m:ZMod p)*X+C (q25 m:ZMod p):=by
  rw [q361 hα hm0]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
lemma q201 (b c r:ZMod p) (hr:r^2+b*r+c=0) :
    X^2+C b*X+C c=(X-C r)*(X-C (-b-r)):=by
  have hc:c = -(r^2)-b*r:=by linear_combination hr
  rw [hc]
  simp only [map_sub,map_neg,map_mul,map_pow]
  ring
lemma q220 (b c:ZMod p):(X^2+C b*X+C c).natDegree=2:=by
  compute_degree!
lemma monic_quad (b c:ZMod p):(X^2+C b*X+C c).Monic:=by
  monicity!
lemma q325 (b c:ZMod p) (h:∀ x:ZMod p,x^2+b*x+c≠0) :
    Irreducible (X^2+C b*X+C c):=by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [q220]; decide
  · intro x hx
    apply h x
    rw [IsRoot.def,eval_add,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C] at hx
    exact hx
include hα hK hm in
theorem q349 {r:ZMod p} (hr:r^2+(q19 m:ZMod p)*r+q25 m=0) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p =
      {X-C r,X-C (-(q19 m:ZMod p)-r)}:=by
  unfold RingOfIntegers.monicFactorsMod
  rw [q134 hα p hm.ne_zero,q201 p _ _ r hr,
    UniqueFactorizationMonoid.normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self,(monic_X_sub_C _).normalize_eq_self,
    Multiset.singleton_add,Multiset.toFinset_cons,Multiset.toFinset_singleton]
include hα hK hm in
theorem q330
    (h:∀ x:ZMod p,x^2+(q19 m:ZMod p)*x+q25 m≠0) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p =
      {X^2+C (q19 m:ZMod p)*X+C (q25 m:ZMod p)}:=by
  unfold RingOfIntegers.monicFactorsMod
  rw [q134 hα p hm.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (q325 p _ _ h),
    (monic_quad p _ _).normalize_eq_self,Multiset.toFinset_singleton]
include hα hK hm in
theorem q117 :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard =
      (RingOfIntegers.monicFactorsMod (omegaInt hα) p).card:=by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p)),
    Nat.card_eq_finsetCard]
include hα hK hm in
theorem q128 {P:Ideal (𝓞 K)} (hP:P∈primesOver (span {(p : ℤ)}) (𝓞 K)) :
    P.inertiaDeg ℤ =
      ((Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p) ⟨P,hP⟩ :
        (ZMod p)[X])).natDegree:=by
  set e:=Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p)
  have:=Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (q60 hα hK hm p) (e ⟨P,hP⟩).2
  rwa [Subtype.coe_eta,e.symm_apply_apply] at this
lemma q372 (hpd:¬ p∣disc m) {r:ZMod p}
    (hr:r^2+(q19 m:ZMod p)*r+q25 m=0):r ≠ -(q19 m:ZMod p)-r:=by
  intro heq
  apply hpd
  rw [← ZMod.natCast_eq_zero_iff]
  have hdisc:(q19 m:ZMod p)^2-4*(q25 m:ZMod p) = -(disc m:ZMod p):=by
    exact_mod_cast congrArg (Int.cast (R:=ZMod p)) (q337 m)
  linear_combination hdisc+(-(2*r+(q19 m:ZMod p)))*heq+4*hr
lemma q195 (hp2:p≠2):(2:ZMod p)≠0:=by
  intro h
  have:((2 : ℕ):ZMod p)=0:=by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
theorem q343 (hp2:p≠2) :
    (∃ x:ZMod p,x^2+(q19 m:ZMod p)*x+q25 m=0)↔IsSquare (-(m:ZMod p)):=by
  have h2:=q195 p hp2
  unfold q19 q25
  split_ifs with h3
  · obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
    have hc':((m+1)/4 : ℕ)=c:=by omega
    rw [hc']
    push_cast
    have hc4:(m:ZMod p)+1=4*c:=by
      have:=congrArg (Nat.cast (R:=ZMod p)) hc
      push_cast at this
      exact this
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨2*x-1,by linear_combination (-4:ZMod p)*hx+(-1:ZMod p)*hc4⟩
    · rintro ⟨y,hy⟩
      refine ⟨(y+1)*2⁻¹,?_⟩
      have hi:(2:ZMod p)*2⁻¹ = 1:=mul_inv_cancel₀ h2
      have h4:(4:ZMod p)≠0:=by
        have:(4:ZMod p)=2*2:=by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have key:(4:ZMod p)*(((y+1)*2⁻¹)^2 + -1*((y+1)*2⁻¹)+c)=0:=by
        linear_combination ((y+1)^2*(2*2⁻¹ + 1))*hi+(-2*(y+1))*hi
          + (-1:ZMod p)*hy+(-1:ZMod p)*hc4
      exact (mul_eq_zero.mp key).resolve_left h4
  · push_cast
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,by linear_combination -hx⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,by linear_combination -hy⟩
theorem q368 (h3:m%4=3) :
    (∃ x:ZMod 2,x^2+(q19 m:ZMod 2)*x+q25 m=0)↔m%8=7:=by
  unfold q19 q25
  rw [if_pos h3,if_pos h3]
  obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
  have hc':((m+1)/4 : ℕ)=c:=by omega
  rw [hc']
  have key:∀ c':ZMod 2,(∃ x:ZMod 2,x^2+((-1 : ℤ):ZMod 2)*x+((c':ZMod 2))=0) ↔
      c'=0:=by decide
  rw [show ((c : ℤ):ZMod 2)=((c : ℕ):ZMod 2) from Int.cast_natCast c,key,
    ZMod.natCast_eq_zero_iff_even,Nat.even_iff]
  omega
include hm in
theorem q172 (hpd:¬ p∣disc m) :
    kroneckerChar m (p:ZMod (disc m))=1 ↔
      ∃ x:ZMod p,x^2+(q19 m:ZMod p)*x+q25 m=0:=by
  by_cases hp2:p=2
  · subst hp2
    have h3:m%4=3:=by
      by_contra h3
      exact hpd (by rw [q79 h3]; exact ⟨2*m,by ring⟩)
    rw [q368 h3,show ((2 : ℕ):ZMod (disc m))=2 from Nat.cast_ofNat,
      q348 h3,ZMod.χ₈_nat_eq_if_mod_eight]
    have h8:m%8=3∨m%8=7:=by omega
    rcases h8 with h | h
    · rw [if_neg (by omega),if_neg (by omega)]
      norm_num
      omega
    · rw [if_neg (by omega),if_pos (by omega)]
      norm_num
      exact h
  · rw [q288 hm hp2 hpd,q343 p hp2]
theorem q306 (hpd:¬ p∣disc m) :
    kroneckerChar m (p:ZMod (disc m))=1∨kroneckerChar m (p:ZMod (disc m)) = -1:=by
  have hcop:IsCoprime (p : ℤ) (disc m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpd)
  have hne:kroneckerChar m (p:ZMod (disc m))≠0:=by
    rw [← Int.cast_natCast (R:=ZMod (disc m))]
    exact (DirichletCharacter.apply_ne_zero_iff _ _).mpr hcop
  rcases q335 m (p:ZMod (disc m)) with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h
include hα hK hm in
theorem q272 (hpd:¬ p∣disc m)
    (h1:kroneckerChar m (p:ZMod (disc m))=1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard=2 ∧
      ∀ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P.inertiaDeg ℤ = 1:=by
  obtain ⟨r,hr⟩ := (q172 hm p hpd).mp h1
  have hF:=q349 hα hK hm p hr
  have hne:X-C r≠X-C (-(q19 m:ZMod p)-r):=by
    intro h
    exact q372 p hpd hr (C_inj.mp (sub_right_injective h))
  constructor
  · rw [q117 hα hK hm p,hF]
    exact Finset.card_pair_eq_two_iff.mpr hne
  · intro P hP
    rw [q128 hα hK hm p hP]
    have hmem:=(Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p) ⟨P,hP⟩).2
    rw [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h | h<;>rw [h,natDegree_X_sub_C]
include hα hK hm in
theorem q271 (hpd:¬ p∣disc m)
    (h1:kroneckerChar m (p:ZMod (disc m)) = -1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard=1 ∧
      ∀ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P.inertiaDeg ℤ = 2:=by
  have hno:∀ x:ZMod p,x^2+(q19 m:ZMod p)*x+q25 m≠0:=by
    intro x hx
    have:=(q172 hm p hpd).mpr ⟨x,hx⟩
    rw [h1] at this
    norm_num at this
  have hF:=q330 hα hK hm p hno
  constructor
  · rw [q117 hα hK hm p,hF,Finset.card_singleton]
  · intro P hP
    rw [q128 hα hK hm p hP]
    have hmem:=(Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p) ⟨P,hP⟩).2
    rw [Finset.mem_singleton] at hmem
    rw [hmem,q220]
end Prime
end Setup
end CN1.q52
end
namespace q47
open NumberField Ideal
variable (K:Type*) [Field K] [NumberField K]
noncomputable def cnt (n : ℕ) : ℕ := {I:Ideal (𝓞 K) | absNorm I=n}.ncard
def Split (p : ℕ):Prop:=∃ P Q:Ideal (𝓞 K),P ≠ ⊥ ∧ Q ≠ ⊥ ∧ absNorm P=p∧absNorm Q=p ∧
  (∀ I:Ideal (𝓞 K),P∣I→ Q∣I→ P*Q∣I) ∧
  (∀ I:Ideal (𝓞 K),I ≠ ⊥ → p∣absNorm I→ P∣I∨Q∣I)
def One (p q : ℕ):Prop:=∃ P:Ideal (𝓞 K),P ≠ ⊥ ∧ absNorm P=q ∧
  ∀ I:Ideal (𝓞 K),I ≠ ⊥ → p∣absNorm I→ P∣I
variable {K}
theorem fin (n : ℕ):{I:Ideal (𝓞 K) | absNorm I=n}.Finite:=finite_setOfPred_absNorm_eq n
theorem cnt_eq (n : ℕ):Nat.card {I:Ideal (𝓞 K) // absNorm I=n}=cnt K n:=by
  rw [cnt,← Nat.card_coe_set_eq]; rfl
theorem q458:cnt K 1=1:=by
  have:{I:Ideal (𝓞 K) | absNorm I=1}={⊤}:=by
    ext I; simp only [Set.mem_setOf_eq,Set.mem_singleton_iff,absNorm_eq_one_iff]
  rw [cnt,this,Set.ncard_singleton]
theorem q85 {I:Ideal (𝓞 K)} {n : ℕ} (hn:0< n) (h:absNorm I=n):I ≠ ⊥ := by
  intro hI; rw [hI,absNorm_bot] at h; omega
theorem q165 (J:Ideal (𝓞 K)) (hJ:J ≠ ⊥) (n : ℕ) (hd:absNorm J∣n) :
    {I:Ideal (𝓞 K) | absNorm I=n∧J∣I}.ncard=cnt K (n/absNorm J):=by
  have hJn:0< absNorm J:=Nat.pos_of_ne_zero (by rwa [Ne,absNorm_eq_zero_iff])
  have himg:{I:Ideal (𝓞 K) | absNorm I=n∧J∣I} =
      (J * ·) '' {I | absNorm I=n/absNorm J}:=by
    ext I
    simp only [Set.mem_setOf_eq,Set.mem_image]
    constructor
    · rintro ⟨hI,⟨I',rfl⟩⟩
      refine ⟨I',?_,rfl⟩
      rw [map_mul] at hI
      rw [← hI,Nat.mul_div_cancel_left _ hJn]
    · rintro ⟨I',hI',rfl⟩
      refine ⟨?_,dvd_mul_right J I'⟩
      rw [map_mul,hI',Nat.mul_div_cancel' hd]
  rw [himg,Set.ncard_image_of_injective _ (fun a b h=>mul_left_cancel₀ hJ h),cnt]
theorem q418 (J:Ideal (𝓞 K)) (n : ℕ) (hd:¬ absNorm J∣n) :
    {I:Ideal (𝓞 K) | absNorm I=n∧J∣I} = ∅ := by
  ext I
  simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_and]
  rintro rfl ⟨I',rfl⟩
  exact hd (by rw [map_mul]; exact dvd_mul_right _ _)
theorem q255 (J:Ideal (𝓞 K)) (hJ:J ≠ ⊥) (n : ℕ) :
    {I:Ideal (𝓞 K) | absNorm I=n∧J∣I}.ncard =
      if absNorm J∣n then cnt K (n/absNorm J) else 0:=by
  split_ifs with hd
  · exact q165 J hJ n hd
  · rw [q418 J n hd,Set.ncard_empty]
theorem q257 {p q : ℕ} (h:One K p q) (n : ℕ) (hn:0< n) (hp:p∣n) :
    cnt K n=if q∣n then cnt K (n/q) else 0:=by
  obtain ⟨P,hP,hPq,hdiv⟩ := h
  have:{I:Ideal (𝓞 K) | absNorm I=n}={I:Ideal (𝓞 K) | absNorm I=n∧P∣I}:=by
    ext I
    simp only [Set.mem_setOf_eq]
    exact ⟨fun hI=>⟨hI,hdiv I (q85 hn hI) (hI ▸ hp)⟩,fun h=>h.1⟩
  rw [cnt,this,q255 P hP,hPq]
theorem q442 {p : ℕ} (h:Split K p) (n : ℕ) (hn:0< n) (hp:p∣n) :
    cnt K n+(if p*p∣n then cnt K (n/(p*p)) else 0)=2*cnt K (n/p):=by
  obtain ⟨P,Q,hP,hQ,hPn,hQn,hPQ,hdiv⟩ := h
  have hPQ0:P*Q ≠ ⊥ := mul_ne_zero hP hQ
  set A:={I:Ideal (𝓞 K) | absNorm I=n∧P∣I}
  set B:={I:Ideal (𝓞 K) | absNorm I=n∧Q∣I}
  have hU:A∪B={I:Ideal (𝓞 K) | absNorm I=n}:=by
    ext I
    simp only [A,B,Set.mem_union,Set.mem_setOf_eq]
    constructor
    · rintro (h | h)<;>exact h.1
    · intro hI
      rcases hdiv I (q85 hn hI) (hI ▸ hp) with h | h
      · exact Or.inl ⟨hI,h⟩
      · exact Or.inr ⟨hI,h⟩
  have hI:A∩B={I:Ideal (𝓞 K) | absNorm I=n∧P*Q∣I}:=by
    ext I
    simp only [A,B,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨_,h3⟩⟩; exact ⟨h1,hPQ I h2 h3⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨h1,(dvd_mul_right P Q).trans h2⟩,⟨h1,(dvd_mul_left Q P).trans h2⟩⟩
  have key:=Set.ncard_union_add_ncard_inter A B ((fin n).subset fun I h=>h.1)
    ((fin n).subset fun I h=>h.1)
  rw [hU,hI] at key
  have hA:A.ncard=cnt K (n/p):=by rw [q165 P hP n (hPn ▸ hp),hPn]
  have hB:B.ncard=cnt K (n/p):=by rw [q165 Q hQ n (hQn ▸ hp),hQn]
  rw [q255 _ hPQ0,map_mul,hPn,hQn,hA,hB] at key
  rw [cnt]; omega
section Sums
variable (χ : ℕ → ℤ) (hmul:∀ a b,χ (a*b) = χ a * χ b) (h1 : χ 1=1)
include hmul h1
theorem chi_pow (p j : ℕ) : χ (p^j) = χ p^j:=by
  induction j with
  | zero=>simp [h1]
  | succ j ih=>rw [pow_succ,hmul,ih,pow_succ]
theorem q419 (p : ℕ) (hp:p.Prime) (e m : ℕ) (hpm:¬ p∣m) :
    ∑ d∈(p^e*m).divisors,χ d=(∑ j∈Finset.range (e+1),χ p^j) * ∑ d∈m.divisors,χ d:=by
  let χA:ArithmeticFunction ℤ := ⟨fun d=>if d=0 then 0 else χ d,by simp⟩
  have hχA : χA.IsMultiplicative:=by
    refine ⟨by simp [χA,h1],fun {a b} _ => ?_⟩
    by_cases ha:a=0
    · simp [χA,ha]
    by_cases hb:b=0
    · simp [χA,hb]
    simp [χA,ha,hb,hmul]
  have hf:=ArithmeticFunction.isMultiplicative_zeta.natCast.mul hχA
  have hval:∀ x,((ArithmeticFunction.zeta:ArithmeticFunction ℤ) * χA) x = ∑ d∈x.divisors,χ d:=by
    intro x
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have:d≠0:=Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [χA,this]
  have hcop:(p^e).Coprime m:=Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  rw [← hval,hf.map_mul_of_coprime hcop,hval,hval,Nat.sum_divisors_prime_pow hp]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>chi_pow χ hmul h1 p j
end Sums
theorem count (χ : ℕ → ℤ) (hmul:∀ a b,χ (a*b) = χ a * χ b) (h1 : χ 1=1)
    (hdata:∀ p,p.Prime →
      (χ p=1∧Split K p)∨(χ p = -1∧One K p (p*p))∨(χ p=0∧One K p p)) :
    ∀ n,0< n→ (cnt K n : ℤ) = ∑ d∈n.divisors,χ d:=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases hn1:n=1
  · subst hn1; simp [q458,h1]
  obtain ⟨p,hp,hpn⟩ : ∃ p,p.Prime∧p∣n:=⟨n.minFac,Nat.minFac_prime hn1,Nat.minFac_dvd n⟩
  obtain ⟨e,m,hpm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm:0< m:=Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hp0:=hp.pos
  obtain ⟨k,rfl⟩ : ∃ k,e=k+1:=by
    rcases e with _ | k
    · simp at hpn; exact absurd hpn hpm
    · exact ⟨k,rfl⟩
  have hS:=q419 χ hmul h1 p hp
  have hd1:p^(k+1)*m/p=p^k*m :=
    Nat.div_eq_of_eq_mul_left hp0 (by ring)
  have hpos1:0< p^k*m:=Nat.mul_pos (Nat.pow_pos (n:=k) hp0) hm
  have hlt1:p^k*m< p^(k+1)*m:=by
    have h:=Nat.mul_lt_mul_of_pos_left hp.one_lt hpos1
    calc _ =p^k*m*1:=by ring
      _ < _ :=h
      _ =_ :=by ring
  have ih1:=ih _ hlt1 hpos1
  rw [hS k m hpm] at ih1
  rw [hS (k+1) m hpm]
  have hpp:p*p∣p^(k+1)*m↔1≤ k:=by
    constructor
    · intro h
      by_contra hk
      have hk0:k=0:=by omega
      subst hk0
      simp only [zero_add,pow_one] at h
      exact hpm ((Nat.mul_dvd_mul_iff_left hp0).1 h)
    · intro hk
      obtain ⟨j,rfl⟩ : ∃ j,k=j+1:=⟨k-1,by omega⟩
      exact ⟨p^j*m,by ring⟩
  rcases hdata p hp with ⟨hχ,hsp⟩ | ⟨hχ,hin⟩ | ⟨hχ,hra⟩
  · have hr:=q442 hsp _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [hd1] at hr
    rw [hχ] at ih1 ⊢
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at ih1 ⊢
    rcases k with _ | j
    · have:¬ p*p∣p^(0+1)*m:=fun h=>absurd ((hpp).1 h) (by omega)
      rw [if_neg this] at hr
      simp only [zero_add,pow_zero,one_mul] at ih1 hr ⊢
      have:=congrArg (fun x : ℕ => (x : ℤ)) hr
      push_cast at this
      push_cast at ih1 ⊢
      linarith
    · rw [if_pos ((hpp).2 (by omega))] at hr
      have hd2:p^(j+1+1)*m/(p*p)=p^j*m :=
        Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp0 hp0) (by ring)
      rw [hd2] at hr
      have hlt2:p^j*m< p^(j+1+1)*m:=by
        have:p^j*m< p^(j+1)*m:=by
          have h:=Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos (Nat.pow_pos (n:=j) hp0) hm)
          calc _ =p^j*m*1:=by ring
            _ < _ :=h
            _ =_ :=by ring
        exact this.trans hlt1
      have ih2:=ih _ hlt2 (Nat.mul_pos (Nat.pow_pos (n:=j) hp0) hm)
      rw [hS j m hpm,hχ] at ih2
      simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at ih2
      have:=congrArg (fun x : ℕ => (x : ℤ)) hr
      push_cast at this ih1 ih2 ⊢
      linear_combination this-ih2+2*ih1
  · have hr:=q257 hin _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [hχ] at ih1 ⊢
    rcases k with _ | j
    · have:¬ p*p∣p^(0+1)*m:=fun h=>absurd ((hpp).1 h) (by omega)
      rw [if_neg this] at hr
      rw [hr]; simp [Finset.sum_range_succ]
    · rw [if_pos ((hpp).2 (by omega))] at hr
      have hd2:p^(j+1+1)*m/(p*p)=p^j*m :=
        Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp0 hp0) (by ring)
      rw [hd2] at hr
      have hlt2:p^j*m< p^(j+1+1)*m:=by
        have:p^j*m< p^(j+1)*m:=by
          have h:=Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos (Nat.pow_pos (n:=j) hp0) hm)
          calc _ =p^j*m*1:=by ring
            _ < _ :=h
            _ =_ :=by ring
        exact this.trans hlt1
      have ih2:=ih _ hlt2 (Nat.mul_pos (Nat.pow_pos (n:=j) hp0) hm)
      rw [hS j m hpm,hχ] at ih2
      rw [hr,ih2,Finset.sum_range_succ _ (j+1+1),Finset.sum_range_succ _ (j+1)]
      ring_nf
  · have hr:=q257 hra _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [if_pos (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m),hd1] at hr
    rw [hχ] at ih1 ⊢
    rw [hr,ih1,Finset.sum_range_succ _ (k+1)]
    simp
section Primes
theorem q233 (p : ℕ) [hp:Fact p.Prime] (I:Ideal (𝓞 K)) (hI:p∣absNorm I) :
    ∃ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P∣I:=by
  obtain ⟨P,hPm,hPu,hPI⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp.out I hI
  exact ⟨P,⟨hPm.isPrime,⟨hPu.symm⟩⟩,hPI⟩
theorem q154 (p : ℕ) [hp:Fact p.Prime] {P:Ideal (𝓞 K)}
    (hP:P∈primesOver (span {(p : ℤ)}) (𝓞 K)):absNorm P=p^P.inertiaDeg ℤ := by
  haveI:=hP.1; haveI:=hP.2
  exact (pow_inertiaDeg p P).symm
theorem one_of (p : ℕ) [hp:Fact p.Prime] (f : ℕ)
    (h1:(primesOver (span {(p : ℤ)}) (𝓞 K)).ncard=1)
    (hf:∀ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P.inertiaDeg ℤ = f):One K p (p^f):=by
  obtain ⟨P,hP⟩ := Set.ncard_eq_one.mp h1
  have hPm:P∈primesOver (span {(p : ℤ)}) (𝓞 K):=by rw [hP]; rfl
  have hn:absNorm P=p^f:=by rw [q154 p hPm,hf P hPm]
  refine ⟨P,q85 (pow_pos hp.out.pos f) hn,hn,fun I _ hpI => ?_⟩
  obtain ⟨Q,hQ,hQI⟩ := q233 p I hpI
  rw [hP,Set.mem_singleton_iff] at hQ
  exact hQ ▸ hQI
theorem q454 (p : ℕ) [hp:Fact p.Prime]
    (h2:(primesOver (span {(p : ℤ)}) (𝓞 K)).ncard=2)
    (hf:∀ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P.inertiaDeg ℤ = 1):Split K p:=by
  obtain ⟨P,Q,hPQ,hS⟩ := Set.ncard_eq_two.mp h2
  have hPm:P∈primesOver (span {(p : ℤ)}) (𝓞 K):=by rw [hS]; simp
  have hQm:Q∈primesOver (span {(p : ℤ)}) (𝓞 K):=by rw [hS]; simp
  have nP:absNorm P=p:=by rw [q154 p hPm,hf P hPm,pow_one]
  have nQ:absNorm Q=p:=by rw [q154 p hQm,hf Q hQm,pow_one]
  have hPb:=q85 hp.out.pos nP
  have hQb:=q85 hp.out.pos nQ
  refine ⟨P,Q,hPb,hQb,nP,nQ,fun I hPI hQI => ?_,fun I _ hpI => ?_⟩
  · haveI:P.IsMaximal:=hPm.1.isMaximal hPb
    haveI:Q.IsMaximal:=hQm.1.isMaximal hQb
    have hcop:P ⊔ Q = ⊤ := Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› hPQ
    rw [Ideal.dvd_iff_le] at hPI hQI ⊢
    rw [Ideal.mul_eq_inf_of_coprime hcop]
    exact le_inf hPI hQI
  · obtain ⟨R,hR,hRI⟩ := q233 p I hpI
    rw [hS] at hR
    rcases hR with rfl | hR
    · exact Or.inl hRI
    · rw [Set.mem_singleton_iff] at hR; subst hR; exact Or.inr hRI
end Primes
end q47
section
namespace CN1.q52
open NumberField Polynomial Ideal
section Setup
variable {K:Type*} [Field K] [NumberField K] {m : ℕ} {α : K} (hα : α ^ 2 = -(m:K))
  (hK:Module.finrank ℚ K=2) (hm:Squarefree m)
section Prime
variable (p : ℕ) [hp:Fact p.Prime]
include hα hK hm in
theorem q338 {r:ZMod p}
    (hr:r^2+(q19 m:ZMod p)*r+q25 m=0) (hrr : -(q19 m:ZMod p)-r=r) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p={X-C r}:=by
  unfold RingOfIntegers.monicFactorsMod
  rw [q134 hα p hm.ne_zero,q201 p _ _ r hr,hrr,
    UniqueFactorizationMonoid.normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self,Multiset.singleton_add,Multiset.toFinset_cons,
    Multiset.toFinset_singleton,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
include hα hK hm in
theorem q455 (h3:m%4=3) (hpm:p∣m) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard=1 ∧
      ∀ P∈primesOver (span {(p : ℤ)}) (𝓞 K),P.inertiaDeg ℤ = 1:=by
  have hp2:p≠2:=by rintro rfl; omega
  have h2:=q195 p hp2
  have hi:(2:ZMod p)*2⁻¹ = 1:=mul_inv_cancel₀ h2
  have hm0:(m:ZMod p)=0:=(ZMod.natCast_eq_zero_iff m p).mpr hpm
  obtain ⟨c,hc⟩ : (4 : ℕ)∣m+1:=by omega
  have hc':((m+1)/4 : ℕ)=c:=by omega
  have hc4:(m:ZMod p)+1=4*c:=by
    have:=congrArg (Nat.cast (R:=ZMod p)) hc
    push_cast at this
    exact this
  have hb:(q19 m:ZMod p) = -1:=by simp [q19,h3]
  have hcc:(q25 m:ZMod p)=c:=by simp [q25,h3,hc']
  set r:ZMod p:=2⁻¹
  have h4:(4:ZMod p)≠0:=by
    have:(4:ZMod p)=2*2:=by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hr:r^2+(q19 m:ZMod p)*r+q25 m=0:=by
    rw [hb,hcc]
    have key:(4:ZMod p)*(r^2 + -1*r+c)=0:=by
      linear_combination (2*r-1)*hi-hc4+hm0
    exact (mul_eq_zero.mp key).resolve_left h4
  have hrr : -(q19 m:ZMod p)-r=r:=by
    rw [hb]; linear_combination -hi
  have hF:=q338 hα hK hm p hr hrr
  constructor
  · rw [q117 hα hK hm p,hF,Finset.card_singleton]
  · intro P hP
    rw [q128 hα hK hm p hP]
    have hmem:=(Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (q60 hα hK hm p) ⟨P,hP⟩).2
    rw [Finset.mem_singleton] at hmem
    rw [hmem,natDegree_X_sub_C]
end Prime
include hα hK hm in
theorem q420 (h3:m%4=3) (p : ℕ) (hpp:p.Prime) :
    (jacobiSym (p : ℤ) m=1∧q47.Split K p) ∨
      (jacobiSym (p : ℤ) m = -1∧q47.One K p (p*p)) ∨
      (jacobiSym (p : ℤ) m=0∧q47.One K p p):=by
  haveI:Fact p.Prime:=⟨hpp⟩
  by_cases hpm:p∣m
  · right; right
    refine ⟨jacobiSym.eq_zero_iff.mpr ⟨hm.ne_zero,?_⟩,?_⟩
    · rw [Int.gcd_natCast_natCast,Nat.gcd_eq_left hpm]; exact hpp.ne_one
    · obtain ⟨h1,hf⟩ := q455 hα hK hm p h3 hpm
      simpa using q47.one_of p 1 h1 hf
  · have hpd:¬ p∣disc m:=by rwa [q129 h3]
    have hcop:IsCoprime (p : ℤ) (disc m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpd)
    have hk:=q118 h3 hcop
    rw [Int.cast_natCast] at hk
    rcases q306 p hpd with h | h
    · left
      refine ⟨by rw [h] at hk; exact_mod_cast hk.symm,?_⟩
      obtain ⟨h2,hf⟩ := q272 hα hK hm p hpd h
      exact q47.q454 p h2 hf
    · right; left
      refine ⟨by rw [h] at hk; exact_mod_cast hk.symm,?_⟩
      obtain ⟨h2,hf⟩ := q271 hα hK hm p hpd h
      simpa [sq] using q47.one_of p 2 h2 hf
include hα hK hm in
theorem q421 (h3:m%4=3) (n : ℕ) (hn:0< n) :
    (Nat.card {I:Ideal (𝓞 K) // absNorm I=n} : ℤ) = ∑ a∈n.divisors,jacobiSym a m:=by
  rw [q47.cnt_eq]
  exact q47.count (fun d : ℕ => jacobiSym (d : ℤ) m)
    (fun a b=>by push_cast; exact jacobiSym.mul_left _ _ _)
    (by simpa using jacobiSym.one_left m)
    (fun p hp=>q420 hα hK hm h3 p hp) n hn
end Setup
end CN1.q52
end
open Polynomial NumberField Module in
private theorem q244 :
    OMA.q37.H1:=by
  intro s hs hsq h8
  letI:Fact (Irreducible (X^2+C (s:ℚ))) :=
    ⟨OMA.q37.quad_irred hs⟩
  let K:=AdjoinRoot (X^2+C (s:ℚ))
  let δ : K:=AdjoinRoot.root (X^2+C (s:ℚ))
  have ds : δ^2=-(s:K):=by
    have h:=AdjoinRoot.eval₂_root (X^2+C (s:ℚ))
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [δ,map_natCast] using h
  have rank:finrank ℚ K=2:=by
    let f : ℚ[X]:=X^2+C (s:ℚ)
    have nz:f≠0 :=
      (OMA.q37.quad_irred hs).ne_zero
    change finrank ℚ (AdjoinRoot f)=2
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_add_C
  exact CN1.q52.q421 ds rank hsq (by omega)
end
section
open Polynomial NumberField
namespace q261
variable (s : ℕ) [Fact (Irreducible (X^2+C (s : ℚ)))]
theorem q73:(X^2+C (s : ℚ)).Monic:=monic_X_pow_add_C _ (by norm_num)
theorem q221:(X^2+C (s : ℚ)).natDegree=2:=natDegree_X_pow_add_C
abbrev Kq:Type:=AdjoinRoot (X^2+C (s : ℚ))
theorem q155:Module.finrank ℚ (Kq s)=2:=by
  rw [(AdjoinRoot.powerBasis (q73 s).ne_zero).finrank,AdjoinRoot.powerBasis_dim,
    q221]
noncomputable abbrev rt:Kq s:=AdjoinRoot.root (X^2+C (s : ℚ))
theorem q467:rt s^2 = -(s:Kq s):=by
  have h1:(X^2+C (s : ℚ)).eval₂ (AdjoinRoot.of (X^2+C (s : ℚ))) (rt s)=0 :=
    AdjoinRoot.eval₂_root _
  rw [eval₂_add,eval₂_X_pow,eval₂_C] at h1
  have h2:(AdjoinRoot.of (X^2+C (s : ℚ))) (s : ℚ)=(s:Kq s):=map_natCast _ s
  linear_combination h1-h2
noncomputable def al:Kq s:=(1+rt s)/2
theorem q146:2*al s-1=rt s:=by
  unfold al
  rw [mul_div_cancel₀ _ two_ne_zero]
  ring
theorem q263 (h3:s%4=3):al s^2-al s+(((s+1)/4 : ℕ):Kq s)=0:=by
  have h1:(2*al s-1)^2=rt s^2:=by rw [q146]
  rw [q467] at h1
  have hc:((((s+1)/4 : ℕ):Kq s))*4=(s:Kq s)+1:=by
    have:((s+1)/4)*4=s+1:=Nat.div_mul_cancel (by omega)
    exact_mod_cast this
  have h4:(4:Kq s)≠0:=by
    have:(4 : ℚ)≠0:=by norm_num
    exact_mod_cast this
  have key:4*(al s^2-al s+(((s+1)/4 : ℕ):Kq s))=0:=by
    linear_combination h1+hc
  exact (mul_eq_zero.mp key).resolve_left h4
theorem q264 (h3:s%4=3):IsIntegral ℤ (al s):=by
  refine ⟨X^2-X+C (((s+1)/4 : ℕ) : ℤ),?_,?_⟩
  · have heq:(X^2-X+C (((s+1)/4 : ℕ) : ℤ) : ℤ[X]) =
        X^2-(X-C (((s+1)/4 : ℕ) : ℤ)):=by ring
    rw [heq]
    exact monic_X_pow_sub (by rw [degree_X_sub_C]; decide)
  · change aeval (al s) (X^2-X+C (((s+1)/4 : ℕ) : ℤ))=0
    rw [map_add,map_sub,map_pow,aeval_X,aeval_C]
    have h:=q263 s h3
    convert h using 3
    rw [map_natCast]
theorem q245 (h3:s%4=3):IsIntegral ℚ (al s):=(q264 s h3).tower_top
theorem q443:Algebra.adjoin ℚ ({al s}:Set (Kq s)) = ⊤ := by
  apply top_le_iff.mp
  calc (⊤ : Subalgebra ℚ (Kq s))
      = Algebra.adjoin ℚ ({rt s}:Set (Kq s)):=AdjoinRoot.adjoinRoot_eq_top.symm
    _ ≤ Algebra.adjoin ℚ ({al s}:Set (Kq s)):=by
        refine Algebra.adjoin_le ?_
        rintro _ rfl
        have hα := Algebra.self_mem_adjoin_singleton ℚ (al s)
        rw [show rt s=2*al s-1 from (q146 s).symm]
        exact sub_mem (mul_mem (Subalgebra.natCast_mem _ 2) hα) (one_mem _)
noncomputable def apb (h3:s%4=3):PowerBasis ℚ (Kq s) :=
  PowerBasis.ofAdjoinEqTop (q245 s h3) (q443 s)
theorem q258 (h3:s%4=3):(apb s h3).gen=al s:=rfl
theorem q259 (h3:s%4=3):(apb s h3).dim=2:=by
  have h1:Module.finrank ℚ (Kq s)=(apb s h3).dim:=(apb s h3).finrank
  rw [q155] at h1
  exact h1.symm
theorem q431 (h3:s%4=3) :
    minpoly ℚ (al s)=X^2-X+C (((s+1)/4 : ℕ) : ℚ):=by
  have hq_eq:(X^2-X+C (((s+1)/4 : ℕ) : ℚ) : ℚ[X]) =
      X^2-(X-C (((s+1)/4 : ℕ) : ℚ)):=by ring
  have hq_monic:(X^2-X+C (((s+1)/4 : ℕ) : ℚ) : ℚ[X]).Monic:=by
    rw [hq_eq]; exact monic_X_pow_sub (by rw [degree_X_sub_C]; decide)
  have hq_aeval:aeval (al s) (X^2-X+C (((s+1)/4 : ℕ) : ℚ) : ℚ[X])=0:=by
    rw [map_add,map_sub,map_pow,aeval_X,aeval_C]
    have h:=q263 s h3
    simpa using h
  have hq_natDeg:(X^2-X+C (((s+1)/4 : ℕ) : ℚ) : ℚ[X]).natDegree=2:=by
    rw [hq_eq,natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_X_sub_C_le _) (by decide)
  have hmp_natDeg:(minpoly ℚ (al s)).natDegree=2:=by
    have h1:(apb s h3).dim=(minpoly ℚ (al s)).natDegree :=
      PowerBasis.ofAdjoinEqTop_dim _ _
    rw [q259] at h1
    exact h1.symm
  have hmp_monic:(minpoly ℚ (al s)).Monic:=minpoly.monic (q245 s h3)
  obtain ⟨c,hc⟩ := minpoly.dvd ℚ (al s) hq_aeval
  have hc_monic:c.Monic:=Monic.of_mul_monic_left hmp_monic (hc ▸ hq_monic)
  have hsum:(minpoly ℚ (al s)).natDegree+c.natDegree=2:=by
    rw [← natDegree_mul hmp_monic.ne_zero hc_monic.ne_zero,← hc,hq_natDeg]
  have hc_deg:c.natDegree=0:=by omega
  have hc_eq:c=1:=hc_monic.natDegree_eq_zero.mp hc_deg
  rw [hc,hc_eq,mul_one]
theorem rt_minpoly:minpoly ℚ (rt s)=X^2+C (s : ℚ):=by
  have h:=AdjoinRoot.minpoly_root (f:=X^2+C (s : ℚ)) (q73 s).ne_zero
  rw [(q73 s).leadingCoeff,inv_one,C_1,mul_one] at h
  exact h
theorem q459:Algebra.norm ℚ (rt s)=(s : ℚ):=by
  have h1:=Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (AdjoinRoot.powerBasis (q73 s).ne_zero)
  have h2:=AdjoinRoot.minpoly_root (f:=X^2+C (s : ℚ)) (q73 s).ne_zero
  rw [(q73 s).leadingCoeff,inv_one,C_1,mul_one] at h2
  rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.powerBasis_dim,q221] at h1
  erw [h2] at h1
  have h3:((-1 : ℚ)^2*(X^2+C (s : ℚ)).coeff 0)=(s : ℚ):=by
    simp [coeff_add,coeff_X_pow]
  exact h1.trans h3
theorem q444 (h3:s%4=3):Algebra.discr ℚ (apb s h3).basis = -(s : ℚ):=by
  rw [Algebra.discr_powerBasis_eq_norm ℚ (apb s h3),q155]
  have hmp:minpoly ℚ (apb s h3).gen=X^2-X+C (((s+1)/4 : ℕ) : ℚ):=by
    rw [q258]; exact q431 s h3
  rw [hmp]
  have hderiv:derivative (X^2-X+C (((s+1)/4 : ℕ) : ℚ) : ℚ[X])=2*X-1:=by
    simp [derivative_add,derivative_sub,derivative_X]
    ring
  rw [hderiv,map_sub,map_mul,map_ofNat,aeval_X,map_one,q258,
    q146,q459]
  norm_num
theorem q460 (hsq:Squarefree s) (h3:s%4=3) :
    NumberField.discr (Kq s) = -(s : ℤ):=by
  classical
  have hcard:Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 (Kq s)))=2:=by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 (Kq s)),
      NumberField.RingOfIntegers.rank,q155]
  let pb:=apb s h3
  have hdim:pb.dim=2:=q259 s h3
  let e:Fin 2 ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 (Kq s)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let pbBas:Module.Basis (Fin 2) ℚ (Kq s):=pb.basis.reindex (finCongr hdim)
  let iB:Module.Basis (Fin 2) ℚ (Kq s):=(NumberField.integralBasis (Kq s)).reindex e.symm
  have h_pbBas_disc:Algebra.discr ℚ pbBas = -(s : ℚ):=by
    rw [Module.Basis.coe_reindex,Algebra.discr_reindex]
    exact q444 s h3
  have h_iB_disc:Algebra.discr ℚ iB=(NumberField.discr (Kq s) : ℚ):=by
    rw [Module.Basis.coe_reindex,Algebra.discr_reindex,← NumberField.coe_discr]
  have h_pbBas_int:∀ j:Fin 2,IsIntegral ℤ (pbBas j):=fun j↦by
    have:pbBas j=pb.basis ((finCongr hdim).symm j):=by simp [pbBas]
    rw [this,pb.basis_eq_pow]
    exact (q264 s h3).pow _
  let pbLift:Fin 2 → 𝓞 (Kq s):=fun j↦⟨pbBas j,h_pbBas_int j⟩
  let P_int:Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦
    (NumberField.RingOfIntegers.basis (Kq s)).repr (pbLift j) (e i)
  have h_toMatrix_eq:iB.toMatrix pbBas=P_int.map (algebraMap ℤ ℚ):=by
    ext i j
    change iB.repr (pbBas j) i=_
    rw [show iB=(NumberField.integralBasis (Kq s)).reindex e.symm from rfl,
      Module.Basis.repr_reindex_apply,Equiv.symm_symm]
    have h:(pbBas j:Kq s)=(algebraMap (𝓞 (Kq s)) (Kq s)) (pbLift j):=rfl
    rw [h,NumberField.integralBasis_repr_apply]
    rfl
  have h_vecMul:Matrix.vecMul (iB:Fin 2→ Kq s)
      ((P_int.map (algebraMap ℤ ℚ)).map (algebraMap ℚ (Kq s))) =
      (pbBas:Fin 2→ Kq s):=by
    funext j
    change ∑ i,(iB i:Kq s)*(algebraMap ℚ (Kq s)) ((P_int.map (algebraMap ℤ ℚ)) i j) =
      pbBas j
    have h_entry:∀ i,(P_int.map (algebraMap ℤ ℚ)) i j=iB.repr (pbBas j) i:=by
      intro i
      have:=congrFun (congrFun h_toMatrix_eq.symm i) j
      change _ =iB.toMatrix pbBas i j
      exact this
    conv_lhs=>rw [show (fun i↦(iB i:Kq s) *
      (algebraMap ℚ (Kq s)) ((P_int.map (algebraMap ℤ ℚ)) i j)) =
      (fun i↦(iB i:Kq s)*(algebraMap ℚ (Kq s)) (iB.repr (pbBas j) i)) from by
      funext i; rw [h_entry]]
    conv_rhs=>rw [← iB.sum_repr (pbBas j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,mul_comm]
    all_goals rfl
  have h_discr_eq:Algebra.discr ℚ pbBas =
      (P_int.map (algebraMap ℤ ℚ)).det^2*Algebra.discr ℚ iB:=by
    rw [← h_vecMul]
    exact Algebra.discr_of_matrix_vecMul _ _
  have h_det_map:(P_int.map (algebraMap ℤ ℚ)).det=(P_int.det : ℚ):=by
    have:=RingHom.map_det (Int.castRingHom ℚ) P_int
    change _ =(Int.castRingHom ℚ) P_int.det
    rw [this]
    rfl
  rw [h_pbBas_disc,h_iB_disc,h_det_map] at h_discr_eq
  have h_cast_eq : -(s : ℤ)=P_int.det^2*NumberField.discr (Kq s):=by
    exact_mod_cast h_discr_eq
  have h_abs:P_int.det.natAbs^2*(NumberField.discr (Kq s)).natAbs=s:=by
    have h_prod_na:(P_int.det^2*NumberField.discr (Kq s)).natAbs=s:=by
      rw [← h_cast_eq]; simp
    rw [Int.natAbs_mul,Int.natAbs_pow] at h_prod_na
    exact h_prod_na
  have h_unit:IsUnit P_int.det.natAbs:=hsq _ ⟨(NumberField.discr (Kq s)).natAbs,by
    rw [← sq]; exact h_abs.symm⟩
  have h1:P_int.det.natAbs=1:=Nat.isUnit_iff.mp h_unit
  have h2:P_int.det^2=1:=by
    rw [← Int.natAbs_sq,h1]; norm_num
  rw [h2,one_mul] at h_cast_eq
  exact h_cast_eq.symm
end q261
private theorem q246:OMA.q37.H2:=by
  intro s hs hsq hm
  letI:Fact (Irreducible (X^2+C (s : ℚ))):=⟨OMA.q37.quad_irred hs⟩
  exact q261.q460 s hsq (by omega)
end
section
namespace OMA.q260
open Finset Filter
open scoped Topology
theorem q461 (s : ℕ) (h8:s%8=3):jacobiSym 2 s = -1:=by
  have hodd:Odd s:=Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight]
  have h2:s%2=1:=by omega
  simp [h2,h8]
theorem period_sum (s : ℕ) (hs:0< s) (h8:s%8=3) :
    ∑ i∈range s,jacobiSym (i:ℤ) s=0:=by
  set k:=(s+1)/2 with hk
  have hk2:2*k=s+1:=by omega
  have perm : ∑ i∈range s,jacobiSym ((2*i : ℕ):ℤ) s = ∑ i∈range s,jacobiSym (i:ℤ) s:=by
    apply Finset.sum_nbij' (fun i=>2*i%s) (fun i=>k*i%s)
    · intro a _; exact mem_range.mpr (Nat.mod_lt _ hs)
    · intro a _; exact mem_range.mpr (Nat.mod_lt _ hs)
    · intro a ha
      replace ha:=mem_range.mp ha
      have h1:k*(2*a%s) ≡ k*(2*a) [MOD s]:=Nat.ModEq.mul_left k (Nat.mod_modEq _ _)
      have h2:k*(2*a)=s*a+a:=by rw [← mul_assoc,mul_comm k 2,hk2]; ring
      have h3:k*(2*a%s)%s=a%s:=by
        rw [h1,h2]; simp
      rw [h3,Nat.mod_eq_of_lt ha]
    · intro a ha
      replace ha:=mem_range.mp ha
      have h1:2*(k*a%s) ≡ 2*(k*a) [MOD s]:=Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
      have h2:2*(k*a)=s*a+a:=by rw [← mul_assoc,hk2]; ring
      have h3:2*(k*a%s)%s=a%s:=by
        rw [h1,h2]; simp
      rw [h3,Nat.mod_eq_of_lt ha]
    · intro a _
      apply jacobiSym.mod_left'
      push_cast
      rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  have neg : ∑ i∈range s,jacobiSym ((2*i : ℕ):ℤ) s = - ∑ i∈range s,jacobiSym (i:ℤ) s:=by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [jacobiSym.mul_left,q461 s h8]
    ring
  rw [perm] at neg
  linarith
theorem q445 (s : ℕ) (hs:0< s) (h8:s%8=3) (t : ℕ) :
    |∑ i∈range t,(jacobiSym (i:ℤ) s : ℝ)| ≤ s:=by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht:t< s
    · calc |∑ i∈range t,(jacobiSym (i:ℤ) s : ℝ)|
          ≤ ∑ i∈range t,|(jacobiSym (i:ℤ) s : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i∈range t,(1:ℝ):=by
          apply sum_le_sum
          intro i _
          rcases jacobiSym.trichotomy (i:ℤ) s with h | h | h<;>simp [h]
        _ =t:=by simp
        _ ≤ s:=by exact_mod_cast ht.le
    · have e:t=s+(t-s):=by omega
      rw [e,sum_range_add]
      have h0 : ∑ i∈range s,(jacobiSym (i:ℤ) s : ℝ)=0:=by
        exact_mod_cast period_sum s hs h8
      have hsh : ∑ i∈range (t-s),(jacobiSym ((s+i : ℕ):ℤ) s : ℝ)
          = ∑ i∈range (t-s),(jacobiSym (i:ℤ) s : ℝ):=by
        apply sum_congr rfl
        intro i _
        congr 1
        apply jacobiSym.mod_left'
        push_cast
        simp
      rw [h0,zero_add,hsh]
      exact ih _ (by omega)
theorem q466 (c : ℕ → ℝ) (n : ℕ) :
    ∑ k∈Icc 1 n,∑ a∈k.divisors,c a = ∑ a∈Icc 1 n,c a*((n/a : ℕ) : ℝ):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,sum_Icc_succ_top (by omega) (fun a=>c a*(((n+1)/a : ℕ) : ℝ))]
    have hd : ∑ a∈(n+1).divisors,c a
        = ∑ a∈Icc 1 n,(if a∣n+1 then c a else 0)+c (n+1):=by
      have e:(n+1).divisors=(Icc 1 (n+1)).filter (fun a=>a∣n+1):=by
        ext a
        simp only [Nat.mem_divisors,mem_filter,mem_Icc]
        constructor
        · rintro ⟨h,-⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),Nat.le_of_dvd (by omega) h⟩,h⟩
        · rintro ⟨-,h⟩
          exact ⟨h,by omega⟩
      rw [e,sum_filter,sum_Icc_succ_top (by omega),if_pos (dvd_refl _)]
    have hs:∀ a∈Icc 1 n,c a*(((n+1)/a : ℕ) : ℝ)
        = c a*((n/a : ℕ):ℝ)+(if a∣n+1 then c a else 0):=by
      intro a _
      by_cases h:a∣n+1
      · rw [Nat.succ_div_of_dvd h,if_pos h]; push_cast; ring
      · rw [Nat.succ_div_of_not_dvd h,if_neg h]; ring
    rw [hd,sum_congr rfl hs,sum_add_distrib,Nat.div_self (by omega)]
    push_cast
    ring
theorem abel_bound (g w : ℕ → ℝ) (B : ℝ) (hB:∀ k,|∑ i∈range k,g i| ≤ B) (m : ℕ)
    (hw0:∀ i,m≤ i→ 0≤ w i) (hw1:∀ i,m≤ i→ w (i+1)≤ w i) (n : ℕ) (hmn:m≤ n) :
    |∑ i∈Ico m n,w i*g i| ≤ 2*B*w m:=by
  set G : ℕ → ℝ := fun k => ∑ i∈range k,g i with hG
  have key:∀ n,m≤ n →
      |∑ i∈Ico m n,w i*g i-w n*G n+w m*G m| ≤ B*(w m-w n):=by
    intro n hmn
    induction n,hmn using Nat.le_induction with
    | base=>simp
    | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      have hg:g n=G (n+1)-G n:=by simp [G,sum_range_succ]
      have e : ∑ i∈Ico m n,w i*g i+w n*g n-w (n+1)*G (n+1)+w m*G m
          = (∑ i∈Ico m n,w i*g i-w n*G n+w m*G m)+(w n-w (n+1))*G (n+1):=by
        rw [hg]; ring
      rw [e]
      have d0:0≤ w n-w (n+1):=by linarith [hw1 n hmn]
      calc _ ≤ |∑ i∈Ico m n,w i*g i-w n*G n+w m*G m| + |(w n-w (n+1))*G (n+1)| :=
            abs_add_le _ _
        _ ≤ B*(w m-w n)+(w n-w (n+1))*B:=by
          gcongr
          rw [abs_mul,abs_of_nonneg d0]
          gcongr
          exact hB _
        _ =_ :=by ring
  have h1:=abs_le.mp (key n hmn)
  have wn:=hw0 n hmn
  have wm:=hw0 m le_rfl
  have hn:=abs_le.mp (hB n)
  have hm:=abs_le.mp (hB m)
  have a1 : |w n*G n| ≤ w n*B:=by
    rw [abs_mul,abs_of_nonneg wn]; exact mul_le_mul_of_nonneg_left (hB n) wn
  have a2 : |w m*G m| ≤ w m*B:=by
    rw [abs_mul,abs_of_nonneg wm]; exact mul_le_mul_of_nonneg_left (hB m) wm
  have b1:=abs_le.mp a1
  have b2:=abs_le.mp a2
  rw [abs_le]
  constructor<;>nlinarith
theorem term_bound (n a : ℕ) (ha:0< a) (hn:0< n) (x : ℝ) (hx : |x| ≤ 1) :
    |x*((n/a : ℕ) : ℝ)/n-x/a| ≤ 1/n:=by
  have han:(0:ℝ)< a:=by exact_mod_cast ha
  have hnn:(0:ℝ)< n:=by exact_mod_cast hn
  have q1:(a:ℝ)*((n/a : ℕ) : ℝ)≤ n:=by exact_mod_cast Nat.mul_div_le n a
  have q2:(n:ℝ)< a*(((n/a : ℕ) : ℝ)+1):=by exact_mod_cast Nat.lt_mul_div_succ n ha
  have e:x*((n/a : ℕ) : ℝ)/n-x/a=x*((a*((n/a : ℕ) : ℝ)-n)/(a*n)):=by
    field_simp
  rw [e,abs_mul]
  have hy : |(a*((n/a : ℕ) : ℝ)-n)/(a*n)| ≤ 1/n:=by
    rw [abs_div,abs_of_pos (by positivity:(0:ℝ)< a*n),div_le_div_iff₀ (by positivity) hnn]
    have hab : |(a:ℝ)*((n/a : ℕ) : ℝ)-n| ≤ a:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have:=mul_le_mul_of_nonneg_right hab hnn.le
    linarith
  calc |x| * |(a*((n/a : ℕ) : ℝ)-n)/(a*n)| ≤ 1*(1/n):=by
        apply mul_le_mul hx hy (abs_nonneg _) zero_le_one
    _ =1/n:=one_mul _
theorem err_bound (c : ℕ → ℝ) (s : ℝ) (hc:∀ a,|c a| ≤ 1)
    (hB:∀ k,|∑ i∈range k,c i| ≤ s) (Y n : ℕ) (hYn:Y≤ n) (hn:0< n) :
    |(∑ a∈Icc 1 n,c a*((n/a : ℕ) : ℝ))/n - ∑ a∈Icc 1 n,c a/a|
      ≤ Y/n+4*s/(Y+1):=by
  have hnn:(0:ℝ)< n:=by exact_mod_cast hn
  have hY1:(0:ℝ)< (Y:ℝ)+1:=by positivity
  have s0:0≤ s:=le_trans (abs_nonneg _) (hB 0)
  rw [sum_div,← sum_sub_distrib]
  have e1:Icc 1 n=Ico 1 (n+1):=rfl
  rw [e1,← sum_Ico_consecutive _ (by omega:1≤ Y+1) (by omega:Y+1≤ n+1)]
  have A1 : |∑ a∈Ico 1 (Y+1),(c a*((n/a : ℕ) : ℝ)/n-c a/a)| ≤ Y/n:=by
    calc _ ≤ ∑ a∈Ico 1 (Y+1),|c a*((n/a : ℕ) : ℝ)/n-c a/a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a∈Ico 1 (Y+1),(1/(n:ℝ)):=by
        apply sum_le_sum
        intro a ha
        exact term_bound n a (mem_Ico.mp ha).1 hn (c a) (hc a)
      _ =Y/n:=by simp [div_eq_mul_inv]
  have e2 : ∑ a∈Ico (Y+1) (n+1),(c a*((n/a : ℕ) : ℝ)/n-c a/a)
      = ∑ a∈Ico (Y+1) (n+1),(((n/a : ℕ) : ℝ)/n)*c a
        - ∑ a∈Ico (Y+1) (n+1),(1/(a:ℝ))*c a:=by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have A2 : |∑ a∈Ico (Y+1) (n+1),(((n/a : ℕ) : ℝ)/n)*c a| ≤ 2*s/(Y+1):=by
    have h:=abel_bound c (fun a=>((n/a : ℕ) : ℝ)/n) s hB (Y+1)
      (fun i _ =>by positivity)
      (fun i hi=>by
        apply div_le_div_of_nonneg_right _ hnn.le
        exact_mod_cast Nat.div_le_div_left (by omega) (by omega))
      (n+1) (by omega)
    refine h.trans ?_
    have w1:((n/(Y+1) : ℕ) : ℝ)/n≤ 1/(Y+1):=by
      calc ((n/(Y+1) : ℕ) : ℝ)/n≤ ((n:ℝ)/((Y+1 : ℕ) : ℝ))/n:=by
            gcongr
            exact Nat.cast_div_le
        _ =1/(Y+1):=by push_cast; field_simp
    calc 2*s*(((n/(Y+1) : ℕ) : ℝ)/n)≤ 2*s*(1/(Y+1)):=by gcongr
      _ =2*s/(Y+1):=by ring
  have A3 : |∑ a∈Ico (Y+1) (n+1),(1/(a:ℝ))*c a| ≤ 2*s/(Y+1):=by
    have h:=abel_bound c (fun a=>1/(a:ℝ)) s hB (Y+1)
      (fun i _ =>by positivity)
      (fun i hi=>by
        apply one_div_le_one_div_of_le
        · have:(1:ℝ)≤ i:=by exact_mod_cast (by omega:1≤ i)
          linarith
        · push_cast; linarith)
      (n+1) (by omega)
    refine h.trans ?_
    push_cast
    rw [mul_one_div]
  rw [e2]
  calc _ ≤ |∑ a∈Ico 1 (Y+1),(c a*((n/a : ℕ) : ℝ)/n-c a/a)|
        + (|∑ a∈Ico (Y+1) (n+1),(((n/a : ℕ) : ℝ)/n)*c a|
        + |∑ a∈Ico (Y+1) (n+1),(1/(a:ℝ))*c a|):=by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ Y/n+(2*s/(Y+1)+2*s/(Y+1)):=by gcongr
    _ =Y/n+4*s/(Y+1):=by ring
theorem q462 (s : ℕ) (hs:0< s) (h8:s%8=3) (L : ℝ)
    (hL:Tendsto (fun n:ℕ => ∑ a∈Icc 1 n,(jacobiSym a s:ℝ)/(a:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,∑ a∈k.divisors,(jacobiSym a s:ℝ))/(n:ℝ)) atTop (𝓝 L):=by
  set c : ℕ → ℝ := fun a=>(jacobiSym a s : ℝ) with hcdef
  have hc:∀ a,|c a| ≤ 1:=by
    intro a
    rcases jacobiSym.trichotomy (a:ℤ) s with h | h | h<;>simp [c,h]
  have hB:∀ k,|∑ i∈range k,c i| ≤ (s:ℝ):=q445 s hs h8
  have hE:Tendsto (fun n:ℕ => (∑ a∈Icc 1 n,c a*((n/a : ℕ) : ℝ))/n
      - ∑ a∈Icc 1 n,c a/a) atTop (𝓝 0):=by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Y,hY⟩ := exists_nat_gt (8*s / ε)
    obtain ⟨N,hN⟩ := exists_nat_gt (2*Y / ε)
    refine ⟨N+Y+1,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero]
    have hn0:0< n:=by omega
    have hnn:(0:ℝ)< n:=by exact_mod_cast hn0
    refine (err_bound c s hc hB Y n (by omega) hn0).trans_lt ?_
    have hY1:(0:ℝ)< (Y:ℝ)+1:=by positivity
    have t1:(Y:ℝ)/n < ε / 2:=by
      rw [div_lt_iff₀ hnn]
      have:(N:ℝ)+Y+1≤ n:=by exact_mod_cast hn
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have t2:4*(s:ℝ)/(Y+1) < ε / 2:=by
      rw [div_lt_iff₀ hY1]
      rw [div_lt_iff₀ hε] at hY
      nlinarith
    linarith
  have h:=hE.add hL
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  rw [q466 c n]
  ring
end OMA.q260
private theorem q247:OMA.q37.H3:=by
  intro s hs h8 L hL
  exact OMA.q260.q462 s hs h8 L hL
end
section
namespace q40
def IsReducedForm (D : ℕ) (a b c : ℤ):Prop :=
  b^2-4*a*c=-(D:ℤ) ∧ |b|≤a∧a≤c∧Int.gcd (Int.gcd a b) c=1 ∧
  (|b|=a∨a=c→ 0≤b)
end q40
namespace q34
structure q3 (k : ℤ) where
  x : ℤ
  y : ℤ
deriving DecidableEq,Repr
namespace q3
theorem ext {k : ℤ} {z w:q3 k} (hx:z.x=w.x) (hy:z.y=w.y):z=w:=by
  cases z; cases w; simp_all
variable {k : ℤ}
def equiv (k : ℤ):q3 k ≃ QuadraticAlgebra ℤ (-k) 1 where
  toFun z:=⟨z.x,z.y⟩
  invFun q:=⟨q.re,q.im⟩
  left_inv z:=by cases z; rfl
  right_inv q:=by cases q; rfl
instance commRing:CommRing (q3 k):=(equiv k).commRing
instance nontrivial:Nontrivial (q3 k):=(equiv k).nontrivial
@[simp] theorem equiv_re (z:q3 k):(equiv k z).re=z.x:=rfl
@[simp] theorem equiv_im (z:q3 k):(equiv k z).im=z.y:=rfl
theorem equiv_add (z w:q3 k):equiv k (z+w)=equiv k z+equiv k w:=rfl
theorem q249 (z w:q3 k):equiv k (z*w)=equiv k z*equiv k w:=rfl
theorem equiv_zero:equiv k (0:q3 k)=0:=rfl
theorem equiv_one:equiv k (1:q3 k)=1:=rfl
theorem equiv_neg (z:q3 k):equiv k (-z) = -equiv k z:=rfl
theorem equiv_sub (z w:q3 k):equiv k (z-w)=equiv k z-equiv k w:=rfl
@[simp] theorem add_x (z w:q3 k):(z+w).x=z.x+w.x:=rfl
@[simp] theorem add_y (z w:q3 k):(z+w).y=z.y+w.y:=rfl
@[simp] theorem neg_x (z:q3 k):(-z).x = -z.x:=rfl
@[simp] theorem neg_y (z:q3 k):(-z).y = -z.y:=rfl
@[simp] theorem sub_x (z w:q3 k):(z-w).x=z.x-w.x:=rfl
@[simp] theorem sub_y (z w:q3 k):(z-w).y=z.y-w.y:=rfl
@[simp] theorem zero_x:(0:q3 k).x=0:=rfl
@[simp] theorem zero_y:(0:q3 k).y=0:=rfl
@[simp] theorem one_x:(1:q3 k).x=1:=rfl
@[simp] theorem one_y:(1:q3 k).y=0:=rfl
@[simp] theorem natCast_x (n : ℕ):((n:q3 k)).x=n:=rfl
@[simp] theorem natCast_y (n : ℕ):((n:q3 k)).y=0:=rfl
@[simp] theorem intCast_x (n : ℤ):((n:q3 k)).x=n:=rfl
@[simp] theorem intCast_y (n : ℤ):((n:q3 k)).y=0:=rfl
@[simp] theorem mul_x (z w:q3 k) :
    (z*w).x=z.x*w.x-k*z.y*w.y:=by
  have h:=congrArg QuadraticAlgebra.re (q249 (k:=k) z w)
  simp only [QuadraticAlgebra.re_mul,equiv_re,equiv_im] at h
  rw [h]; ring
@[simp] theorem mul_y (z w:q3 k) :
    (z*w).y=z.x*w.y+z.y*w.x+z.y*w.y:=by
  have h:=congrArg QuadraticAlgebra.im (q249 (k:=k) z w)
  simp only [QuadraticAlgebra.im_mul,equiv_re,equiv_im] at h
  rw [h]; ring
def norm (z:q3 k) : ℤ := z.x^2+z.x*z.y+k*z.y^2
def conj (z:q3 k):q3 k:=⟨z.x+z.y,-z.y⟩
def det (z w:q3 k) : ℤ := z.x*w.y-z.y*w.x
@[simp] theorem norm_x (z:q3 k):z.norm=z.x^2+z.x*z.y+k*z.y^2:=rfl
@[simp] theorem conj_x (z:q3 k):z.conj.x=z.x+z.y:=rfl
@[simp] theorem conj_y (z:q3 k):z.conj.y = -z.y:=rfl
@[simp] theorem det_apply (z w:q3 k):det z w=z.x*w.y-z.y*w.x:=rfl
@[simp] theorem norm_zero:(0:q3 k).norm=0:=by simp [norm]
@[simp] theorem norm_one:(1:q3 k).norm=1:=by simp [norm]
theorem conj_mul (z w:q3 k):(z*w).conj=z.conj*w.conj:=by
  apply q3.ext<;>simp [conj]<;>ring
@[simp] theorem conj_zero:(0:q3 k).conj=0:=by apply q3.ext<;>simp [conj]
@[simp] theorem conj_one:(1:q3 k).conj=1:=by apply q3.ext<;>simp [conj]
theorem mul_conj (z:q3 k):z*z.conj=⟨z.norm,0⟩ := by
  apply q3.ext<;>simp [conj,norm]<;>ring
theorem q401 (z:q3 k):z.conj*z=⟨z.norm,0⟩ := by
  apply q3.ext<;>simp [conj,norm]<;>ring
theorem norm_mul (z w:q3 k):(z*w).norm=z.norm*w.norm:=by
  have h:(z*w)*(z*w).conj=(z*z.conj)*(w*w.conj):=by
    rw [conj_mul]; ring
  simp only [mul_conj] at h
  have hx:=congrArg q3.x h
  simpa [mul_x] using hx
theorem q402 (z:q3 k) :
    4*z.norm=(2*z.x+z.y)^2+(4*k-1)*z.y^2:=by
  simp only [norm]; ring
theorem norm_pos {D : ℕ} (hk:4*k-1=(D : ℤ)) (hD:0< D) {z:q3 k}
    (hz:z≠0):0< z.norm:=by
  have h4:(4 : ℤ)*z.norm=(2*z.x+z.y)^2+(D : ℤ)*z.y^2:=by
    rw [q402,hk]
  have hsq:0< (2*z.x+z.y)^2+(D : ℤ)*z.y^2:=by
    rcases eq_or_ne z.y 0 with hy | hy
    · have hx:z.x≠0:=by
        intro hx; apply hz; apply q3.ext<;>simp [hx,hy]
      have:(2*z.x+z.y)^2=(2*z.x)^2:=by rw [hy]; ring
      rw [this,hy]; nlinarith [sq_nonneg (2*z.x),sq_pos_of_ne_zero (by exact mul_ne_zero two_ne_zero hx:2*z.x≠0)]
    · have hDy:0< (D : ℤ)*z.y^2 :=
        mul_pos (by exact_mod_cast hD) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2*z.x+z.y)]
  nlinarith [h4,hsq]
theorem noZeroDivisors {D : ℕ} (hk:4*k-1=(D : ℤ)) (hD:0< D) :
    NoZeroDivisors (q3 k) where
  eq_zero_or_eq_zero_of_mul_eq_zero:=by
    intro z w hzw
    by_contra h
    rw [not_or] at h
    have hz:=norm_pos hk hD h.1
    have hw:=norm_pos hk hD h.2
    have:(z*w).norm=0:=by rw [hzw]; simp [norm]
    rw [norm_mul] at this
    nlinarith [mul_pos hz hw]
theorem isDomain {D : ℕ} (hk:4*k-1=(D : ℤ)) (hD:0< D) :
    IsDomain (q3 k):=by
  have:=noZeroDivisors hk hD
  exact NoZeroDivisors.to_isDomain (q3 k)
@[simp] theorem zsmul_x (u : ℤ) (z:q3 k):(u • z).x=u*z.x:=by
  rw [zsmul_eq_mul]; simp [mul_x]
@[simp] theorem zsmul_y (u : ℤ) (z:q3 k):(u • z).y=u*z.y:=by
  rw [zsmul_eq_mul]; simp [mul_y]
theorem det_antisymm (z w:q3 k):det z w = - det w z:=by
  simp [det]; ring
theorem det_self (z:q3 k):det z z=0:=by simp [det]; ring
theorem det_add_left (α β γ : q3 k):det (α + β) γ = det α γ + det β γ := by
  simp [det]; ring
theorem det_add_right (α β γ : q3 k):det α (β + γ)=det α β + det α γ := by
  simp [det]; ring
theorem q109 (l α β : q3 k) :
    det (l * α) (l * β)=l.norm*det α β := by
  simp [det,norm]; ring
theorem q145 (u v w t : ℤ) (α β : q3 k) :
    det (u • α + w • β) (v • α + t • β)=(u*t-v*w)*det α β := by
  simp only [det,zsmul_x,zsmul_y,add_x,add_y]
  ring
theorem q432 (α β : q3 k):(β * α.conj).y=det α β := by
  simp [conj,det]; ring
theorem q344 (α β : q3 k) :
    2*(β * α.conj).x+(β * α.conj).y=(α + β).norm - α.norm - β.norm:=by
  simp [conj,norm]; ring
end q3
namespace q20
abbrev Form (D : ℕ):={f : ℤ × ℤ × ℤ // 0< f.1∧f.2.1^2-4*f.1*f.2.2 = -(D : ℤ)∧Int.gcd (Int.gcd f.1 f.2.1) f.2.2=1}
def evaluate {D : ℕ} (f:Form D) (x y : ℤ) : ℤ := f.val.1*x^2+f.val.2.1*x*y+f.val.2.2*y^2
def proper {D : ℕ} (f g:Form D):Prop:=∃ u v w z : ℤ,u*z-v*w=1∧∀ x y : ℤ,evaluate f x y=evaluate g (u*x+v*y) (w*x+z*y)
abbrev Reduced (D : ℕ):={f : ℤ × ℤ × ℤ // q40.IsReducedForm D f.1 f.2.1 f.2.2}
theorem c_pos {D : ℕ} (hD:0< D) (f:Form D):0< f.val.2.2:=by
  have hb2:0≤ f.val.2.1^2:=sq_nonneg _
  have hd:(0:ℤ)< (D : ℤ):=Nat.cast_pos.mpr hD
  have hdisc:=f.property.2.1
  have ha:=f.property.1
  nlinarith [hdisc,hb2,ha,hd]
theorem proper_refl {D : ℕ} (f:Form D):proper f f:=by
  refine ⟨1,0,0,1,by norm_num,?_⟩
  intro x y
  simp [evaluate]
theorem q112 {D : ℕ} {f g:Form D} (h:proper f g):proper g f:=by
  obtain ⟨u,v,w,z,hdet,hval⟩ := h
  refine ⟨z,-v,-w,u,?_,?_⟩
  · linear_combination hdet
  · intro x y
    have key:=hval (z*x+(-v)*y) ((-w)*x+u*y)
    have e1:u*(z*x+(-v)*y)+v*((-w)*x+u*y)=(u*z-v*w)*x:=by ring
    have e2:w*(z*x+(-v)*y)+z*((-w)*x+u*y)=(z*u-w*v)*y:=by ring
    have hzu:z*u-w*v=1:=by linear_combination hdet
    rw [e1,hdet,one_mul,e2,hzu,one_mul] at key
    exact key.symm
theorem q86 {D : ℕ} {f g h:Form D} (hfg:proper f g) (hgh:proper g h) :
    proper f h:=by
  obtain ⟨u,v,w,z,h1,H1⟩ := hfg
  obtain ⟨u2,v2,w2,z2,h2,H2⟩ := hgh
  refine ⟨u2*u+v2*w,u2*v+v2*z,w2*u+z2*w,w2*v+z2*z,?_,?_⟩
  · have:(u2*u+v2*w)*(w2*v+z2*z)-(u2*v+v2*z)*(w2*u+z2*w)
        = (u2*z2-v2*w2)*(u*z-v*w):=by ring
    rw [this,h2,h1,one_mul]
  · intro x y
    rw [H1 x y,H2 (u*x+v*y) (w*x+z*y)]
    have e1:u2*(u*x+v*y)+v2*(w*x+z*y)
        = (u2*u+v2*w)*x+(u2*v+v2*z)*y:=by ring
    have e2:w2*(u*x+v*y)+z2*(w*x+z*y)
        = (w2*u+z2*w)*x+(w2*v+z2*z)*y:=by ring
    rw [e1,e2]
lemma q250 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c=Int.gcd (Int.gcd b a) c:=by
  rw [Int.gcd_comm a b]
lemma q446 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c=Int.gcd (Int.gcd a c) b:=by
  rw [Int.gcd_assoc a b c,Int.gcd_assoc a c b,Int.gcd_comm b c]
lemma q447 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c=Int.gcd (Int.gcd c b) a:=by
  rw [q250 a b c,q446 b a c,q250 b c a]
lemma q448 (a b c m : ℤ) :
    Int.gcd (Int.gcd a (b-2*a*m)) (a*m^2-b*m+c)=Int.gcd (Int.gcd a b) c:=by
  have h1:Int.gcd a (b-2*a*m)=Int.gcd a b:=by
    rw [show b-2*a*m=b+(-2*m)*a by ring,Int.gcd_add_mul_right_right]
  rw [h1]
  have hdvd:(Int.gcd a b : ℤ)∣a*m^2-b*m:=by
    have hA:(Int.gcd a b : ℤ)∣a*m^2:=dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) (m^2)
    have hB:(Int.gcd a b : ℤ)∣b*m:=dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) m
    exact dvd_sub hA hB
  obtain ⟨k,hk⟩ := hdvd
  rw [show a*m^2-b*m+c=c+k*(Int.gcd a b : ℤ) by rw [hk]; ring]
  exact Int.gcd_add_mul_right_right (Int.gcd a b : ℤ) c k
lemma q456 (a b c : ℤ) :
    Int.gcd (Int.gcd c (-b)) a=Int.gcd (Int.gcd a b) c:=by
  rw [Int.gcd_neg]
  exact (q447 a b c).symm
def q156 {D : ℕ} (_hD:0< D) (f:Form D) (m : ℤ):Form D :=
  ⟨(f.val.1,f.val.2.1-2*f.val.1*m,f.val.1*m^2-f.val.2.1*m+f.val.2.2),
   f.property.1,
   by linear_combination f.property.2.1,
   (q448 f.val.1 f.val.2.1 f.val.2.2 m).trans f.property.2.2⟩
def q114 {D : ℕ} (hD:0< D) (f:Form D):Form D :=
  ⟨(f.val.2.2,-f.val.2.1,f.val.1),
   c_pos hD f,
   by linear_combination f.property.2.1,
   (q456 f.val.1 f.val.2.1 f.val.2.2).trans f.property.2.2⟩
theorem q410 {D : ℕ} (hD:0< D) (f:Form D) (m : ℤ) :
    proper f (q156 hD f m):=by
  refine ⟨1,m,0,1,by ring,?_⟩
  intro x y
  simp only [q156,evaluate]
  ring_nf
theorem q234 {D : ℕ} (hD:0< D) (f:Form D):proper f (q114 hD f):=by
  refine ⟨0,-1,1,0,by ring,?_⟩
  intro x y
  simp only [q114,evaluate]
  ring
lemma q214 {p : ℤ} (hp:p≠0):1 ≤ |p| := by
  have:=abs_pos.mpr hp; omega
lemma q373 (a b : ℤ) : |a-b| ≤ |a| + |b| := by
  have:=abs_sub_le a 0 b
  rwa [sub_zero,zero_sub,abs_neg] at this
lemma q251 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC:A≤ C) (hApos:0< A)
    (hp:p≠0) (hq:q≠0) :
    C≤ A*p^2+B*p*q+C*q^2:=by
  have hP:1 ≤ |p| := q214 hp
  have hQ:1 ≤ |q| := q214 hq
  have hPQ:1 ≤ |p| * |q| := by
    have:=mul_le_mul hP hQ (by norm_num:(0:ℤ)≤ 1) (by linarith [hP]:(0:ℤ) ≤ |p|)
    simpa using this
  have hBpq : -(A * |p| * |q|)≤ B*p*q:=by
    have h1 : -(|B| * |p| * |q|)≤ B*p*q:=by
      have h:=neg_abs_le (B*p*q)
      rw [abs_mul,abs_mul] at h
      linarith [h]
    have h2 : |B| * |p| * |q| ≤ A * |p| * |q| := by
      have h3:=mul_le_mul_of_nonneg_right hB (mul_nonneg (abs_nonneg p) (abs_nonneg q))
      linarith [h3]
    linarith [h1,h2]
  suffices h:C≤ A*p^2-A * |p| * |q| + C*q^2 by linarith [h,hBpq]
  have hkey:A*p^2-A * |p| * |q| + C*q^2
      = A*(|p| - |q|)^2+A * |p| * |q| + (C-A) * |q| ^ 2:=by
    rw [← sq_abs p,← sq_abs q]; ring
  have h0:0≤ A*(|p| - |q|)^2:=mul_nonneg (le_of_lt hApos) (sq_nonneg _)
  have hAPQ:A≤ A * |p| * |q| := by
    have h3:=mul_le_mul_of_nonneg_left hPQ (le_of_lt hApos)
    linarith [h3]
  have hq2:(1:ℤ) ≤ |q| ^ 2:=by nlinarith [hQ,sq_nonneg (|q| - 1)]
  have hCAQ:C-A≤ (C-A) * |q| ^ 2:=by
    have hc:0≤ C-A:=by linarith
    have h3:=mul_le_mul_of_nonneg_left hq2 hc
    linarith [h3]
  rw [hkey]
  linarith [h0,hAPQ,hCAQ]
lemma q147 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC:A≤ C) (hApos:0< A)
    (hq:q≠0):C≤ A*p^2+B*p*q+C*q^2:=by
  rcases eq_or_ne p 0 with hp | hp
  · subst hp
    have hq2:(1:ℤ)≤ q^2:=by have:=sq_pos_of_ne_zero hq; omega
    have hC:0< C:=lt_of_lt_of_le hApos hAC
    have h4:=mul_le_mul_of_nonneg_left hq2 (le_of_lt hC)
    simpa using h4
  · exact q251 hB hAC hApos hp hq
lemma q230 {A B C p q : ℤ} (hB : |B| ≤ A) (hAC:A≤ C) (hApos:0< A)
    (hpq:p≠0∨q≠0):A≤ A*p^2+B*p*q+C*q^2:=by
  rcases hpq with hp | hq
  · rcases eq_or_ne q 0 with hq0 | hq
    · subst hq0
      have hp2:(1:ℤ)≤ p^2:=by have:=sq_pos_of_ne_zero hp; omega
      have h3:=mul_le_mul_of_nonneg_left hp2 (le_of_lt hApos)
      simpa using h3
    · exact le_trans hAC (q251 hB hAC hApos hp hq)
  · exact le_trans hAC (q147 hB hAC hApos hq)
end q20
namespace q20
lemma q369 {a : ℤ} (ha:0< a) (b : ℤ) :
    ∃ m : ℤ,-a< b-2*a*m∧b-2*a*m≤ a:=by
  have h2a0:(2*a)≠0:=by positivity
  have h2apos:(0 : ℤ)< 2*a:=by linarith
  set q : ℤ := (b+a-1)/(2*a) with hq
  set r : ℤ := (b+a-1)%(2*a) with hr
  have hdecomp:2*a*q+r=b+a-1:=by
    rw [hq,hr,Int.mul_comm (2*a) ((b+a-1)/(2*a))]
    exact Int.ediv_mul_add_emod (b+a-1) (2*a)
  have hr0:0≤ r:=by rw [hr]; exact Int.emod_nonneg _ h2a0
  have hrlt:r< 2*a:=by rw [hr]; exact Int.emod_lt_of_pos _ h2apos
  have hkey:b-2*a*q=r-a+1:=by linarith [hdecomp]
  exact ⟨q,by rw [hkey]; linarith,by rw [hkey]; linarith⟩
theorem q38 {D : ℕ} (hD:0< D) (f:Form D) :
    ∃ g:Form D,q40.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2∧proper f g:=by
  have hmain:∀ n : ℕ,∀ f:Form D,f.val.1.toNat=n →
      ∃ g:Form D,q40.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2 ∧
        proper f g:=by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hn
      obtain ⟨m,hm1,hm2⟩ := q369 f.property.1 f.val.2.1
      let f₁:Form D:=q156 hD f m
      have hb1:f₁.val.2.1=f.val.2.1-2*f.val.1*m:=rfl
      have hb1':f₁.val.1=f.val.1:=rfl
      have hm1' : -f₁.val.1< f₁.val.2.1:=by rw [hb1',hb1]; exact hm1
      have hm2':f₁.val.2.1≤ f₁.val.1:=by rw [hb1',hb1]; exact hm2
      have hb_le : |f₁.val.2.1| ≤ f₁.val.1:=abs_le.mpr ⟨le_of_lt hm1',hm2'⟩
      have hproper₁:proper f f₁:=q410 hD f m
      rcases lt_trichotomy f₁.val.2.2 f₁.val.1 with hlt | heq | hgt
      ·
        have hc1pos:0< f₁.val.2.2:=c_pos hD f₁
        have hltn:f₁.val.2.2.toNat< n:=by
          rw [← hn]
          exact (Int.toNat_lt_toNat f.property.1).2 (by rw [← hb1']; exact hlt)
        obtain ⟨g,hgred,hgprop⟩ := ih f₁.val.2.2.toNat hltn (q114 hD f₁) rfl
        exact ⟨g,hgred,
          q86 hproper₁ (q86 (q234 hD f₁) hgprop)⟩
      ·
        by_cases hb1nn:0≤ f₁.val.2.1
        · refine ⟨f₁,?_,hproper₁⟩
          exact ⟨f₁.property.2.1,hb_le,le_of_eq heq.symm,f₁.property.2.2,fun _ =>hb1nn⟩
        · push Not at hb1nn
          let f₂:Form D:=q114 hD f₁
          have hb2 : |f₂.val.2.1| ≤ f₂.val.1:=by
            show |(-f₁.val.2.1)| ≤ f₁.val.2.2
            rw [abs_neg,heq]
            exact hb_le
          have hle2:f₂.val.1≤ f₂.val.2.2:=by
            show f₁.val.2.2≤ f₁.val.1
            rw [heq]
          have hcond2:(|f₂.val.2.1| = f₂.val.1∨f₂.val.1=f₂.val.2.2)→ 0≤ f₂.val.2.1:=by
            intro _
            show 0 ≤ -f₁.val.2.1
            linarith
          refine ⟨f₂,⟨f₂.property.2.1,hb2,hle2,f₂.property.2.2,hcond2⟩,?_⟩
          exact q86 hproper₁ (q234 hD f₁)
      ·
        have hcond1:(|f₁.val.2.1| = f₁.val.1∨f₁.val.1=f₁.val.2.2)→ 0≤ f₁.val.2.1:=by
          intro h
          rcases h with hb | hc
          · by_contra hneg
            push Not at hneg
            have habs : |f₁.val.2.1| = -f₁.val.2.1:=abs_of_neg hneg
            linarith [hb,habs,hm1']
          · linarith
        exact ⟨f₁,⟨f₁.property.2.1,hb_le,le_of_lt hgt,f₁.property.2.2,hcond1⟩,hproper₁⟩
  exact hmain f.val.1.toNat f rfl
theorem q198 {D : ℕ} (_hD:0< D) {f g:Form D}
    (hf:q40.IsReducedForm D f.val.1 f.val.2.1 f.val.2.2)
    (hg:q40.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2)
    (hfg:proper f g):f=g:=by
  obtain ⟨⟨a,b,c⟩,ha_pos,_hdisc,_hgcd⟩ := f
  obtain ⟨⟨a',b',c'⟩,ha'_pos,_hdisc',_hgcd'⟩ := g
  obtain ⟨u,v,w,z,hdet,hval⟩ := hfg
  have hfg':proper (⟨(a,b,c),⟨ha_pos,_hdisc,_hgcd⟩⟩ : Form D)
      (⟨(a',b',c'),⟨ha'_pos,_hdisc',_hgcd'⟩⟩ : Form D) :=
    ⟨u,v,w,z,hdet,hval⟩
  have hb : |b| ≤ a:=hf.2.1
  have hac:a≤ c:=hf.2.2.1
  have hcondf:(|b| = a∨a=c)→ 0≤ b:=hf.2.2.2.2
  have hbd:b^2-4*a*c = -(D : ℤ):=hf.1
  have hb' : |b'| ≤ a':=hg.2.1
  have ha'c':a'≤ c':=hg.2.2.1
  have hcondg:(|b'| = a'∨a'=c')→ 0≤ b':=hg.2.2.2.2
  have hbd':b'^2-4*a'*c' = -(D : ℤ):=hg.1
  have e1:a=a'*u^2+b'*u*w+c'*w^2:=by
    have h:=hval 1 0
    simpa [evaluate] using h
  have e2:c=a'*v^2+b'*v*z+c'*z^2:=by
    have h:=hval 0 1
    simpa [evaluate] using h
  have e3:a+b+c=a'*(u+v)^2+b'*(u+v)*(w+z)+c'*(w+z)^2:=by
    have h:=hval 1 1
    simpa [evaluate] using h
  have hua:u≠0∨w≠0:=by
    by_contra h
    push Not at h
    obtain ⟨hu,hw⟩ := h
    rw [hu,hw] at hdet
    norm_num at hdet
  have ha'_le_a:a'≤ a:=by
    have h:=q230 hb' ha'c' ha'_pos hua
    rw [e1]
    exact h
  have ha_le_a':a≤ a':=by
    obtain ⟨u2,v2,w2,z2,hdet2,hval2⟩ := q112 hfg'
    have hua2:u2≠0∨w2≠0:=by
      by_contra h
      push Not at h
      obtain ⟨hu,hw⟩ := h
      rw [hu,hw] at hdet2
      norm_num at hdet2
    have e1':a'=a*u2^2+b*u2*w2+c*w2^2:=by
      have h:=hval2 1 0
      simpa [evaluate] using h
    have h:=q230 hb hac ha_pos hua2
    rw [e1']
    exact h
  have haa':a=a':=le_antisymm ha_le_a' ha'_le_a
  by_cases hw0:w=0
  · have huz:u*z=1:=by rw [hw0] at hdet; linarith
    have hbrel:b=b'+2*a*(u*v):=by
      obtain (⟨hu1,hz1⟩ | ⟨hu1,hz1⟩):=Int.eq_one_or_neg_one_of_mul_eq_one' huz
      · have h2:=e2
        rw [hz1] at h2
        have h3:=e3
        rw [hu1,hz1,hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2,h3]
      · have h2:=e2
        rw [hz1] at h2
        have h3:=e3
        rw [hu1,hz1,hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2,h3]
    have hdiff:b-b'=2*a*(u*v):=by linarith [hbrel]
    have hk_le : |u*v| ≤ 1:=by
      have h1 : |b-b'| ≤ |b| + |b'| := q373 b b'
      have h2 : |b-b'| ≤ 2*a:=by linarith [h1,hb,hb',haa']
      have h3 : |b-b'| = 2*a * |u*v| := by
        rw [hdiff,abs_mul,abs_mul]
        rw [abs_of_pos ha_pos,abs_of_pos (by norm_num:(0 : ℤ)< 2)]
      have h2a:(0 : ℤ)< 2*a:=by linarith
      have h4:2*a * |u*v| ≤ 2*a*1:=by linarith [h2,h3]
      exact le_of_mul_le_mul_left h4 h2a
    have hk0:u*v = -1∨u*v=0∨u*v=1:=by
      have:=abs_le.mp hk_le
      omega
    rcases hk0 with hk | hk | hk
    · exfalso
      rw [hk] at hbrel
      have hbneg:b = -a:=by
        have hA:=abs_le.mp hb
        have hB:=abs_le.mp hb'
        linarith
      have hge:0≤ b:=hcondf (Or.inl (by rw [hbneg,abs_neg,abs_of_pos ha_pos]))
      linarith
    · have hbb':b=b':=by rw [hk] at hbrel; linarith
      have hcc':c=c':=by
        have h1:4*a*c=b^2+(D : ℤ):=by linarith [hbd]
        have h2:4*a'*c'=b'^2+(D : ℤ):=by linarith [hbd']
        rw [haa',hbb'] at h1
        have h4:4*a'*c=4*a'*c':=by linarith [h1,h2]
        exact mul_left_cancel₀ (by positivity:(4*a' : ℤ)≠0) h4
      have hval_eq:((a,b,c) : ℤ × ℤ × ℤ)=(a',b',c'):=by rw [haa',hbb',hcc']
      exact Subtype.ext hval_eq
    · exfalso
      rw [hk] at hbrel
      have hb'neg:b' = -a:=by
        have hA:=abs_le.mp hb
        have hB:=abs_le.mp hb'
        linarith
      have hge:0≤ b' :=
        hcondg (Or.inl (by rw [hb'neg,abs_neg,abs_of_pos ha_pos]; exact haa'))
      linarith
  · have hnegw : -w≠0:=neg_ne_zero.mpr hw0
    have hc'_le_a:c'≤ a:=by
      have h:=q147 (p:=u) hb' ha'c' ha'_pos hw0
      rw [← e1] at h
      exact h
    have hc'_eq:c'=a:=le_antisymm hc'_le_a (by rw [haa']; exact ha'c')
    have hval_z:a*z^2+b*z*(-w)+c*(-w)^2=a':=by
      have h:=hval z (-w)
      have h1:u*z+v*(-w)=1:=by linear_combination hdet
      have h2:w*z+z*(-w)=0:=by ring
      rw [h1,h2] at h
      simpa [evaluate] using h
    have hle_ca:c≤ a:=by
      have h:=q147 (p:=z) hb hac ha_pos hnegw
      rw [hval_z,← haa'] at h
      exact h
    have hc_eq_a:c=a:=le_antisymm hle_ca hac
    have hc'c:c'=c:=by rw [hc'_eq,hc_eq_a]
    have hb_nonneg:0≤ b:=hcondf (Or.inr hc_eq_a.symm)
    have ha'c'_eq:a'=c':=by rw [hc'_eq,haa']
    have hb'_nonneg:0≤ b':=hcondg (Or.inr ha'c'_eq)
    have hbsq:b^2=b'^2:=by nlinarith [hbd,hbd',haa',hc'c]
    have hbb':b=b':=by
      have hmul:(b-b')*(b+b')=0:=by linear_combination hbsq
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith
    have hcc':c=c':=by rw [hc_eq_a,hc'_eq]
    have hval_eq:((a,b,c) : ℤ × ℤ × ℤ)=(a',b',c'):=by rw [haa',hbb',hcc']
    exact Subtype.ext hval_eq
lemma q224 {D : ℕ} {a b c : ℤ} (hD:0< D)
    (h:q40.IsReducedForm D a b c):0< a:=by
  have hd:b^2-4*a*c = -(D : ℤ):=h.1
  have hb : |b| ≤ a:=h.2.1
  have hDz:(0 : ℤ)< (D : ℤ):=Nat.cast_pos.mpr hD
  rcases lt_or_eq_of_le (le_trans (abs_nonneg b) hb) with h0 | h0
  · exact h0
  · exfalso
    have hb0:b=0:=by
      have hle : |b| ≤ 0:=by rw [← h0] at hb; exact hb
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg b))
    rw [hb0,← h0] at hd
    norm_num at hd
    linarith
def q61 {D : ℕ} (hD:0< D) (r:Reduced D):Form D :=
  ⟨r.val,q224 hD r.property,r.property.1,r.property.2.2.2.1⟩
noncomputable def q91 {D : ℕ} (hD:0< D) (f:Form D):Reduced D :=
  ⟨(q38 hD f).choose.val,(q38 hD f).choose_spec.1⟩
lemma q449 {D : ℕ} (hD:0< D) {f g:Form D} (hfg:proper f g) :
    q91 hD f=q91 hD g:=by
  have h1:=(q38 hD f).choose_spec
  have h2:=(q38 hD g).choose_spec
  have heq:(q38 hD f).choose=(q38 hD g).choose :=
    q198 hD h1.1 h2.1
      (q86 (q112 h1.2) (q86 hfg h2.2))
  exact Subtype.ext (show (q38 hD f).choose.val =
    (q38 hD g).choose.val from congrArg Subtype.val heq)
noncomputable def q157 {D : ℕ} (hD:0< D):Quot (@proper D)→ Reduced D :=
  Quot.lift (q91 hD) (fun _ _ h=>q449 hD h)
def q166 {D : ℕ} (hD:0< D):Reduced D→ Quot (@proper D) :=
  fun r=>Quot.mk _ (q61 hD r)
lemma q383 {D : ℕ} (hD:0< D) (r:Reduced D) :
    q157 hD (q166 hD r)=r:=by
  apply Subtype.ext
  show (q38 hD (q61 hD r)).choose.val=r.val
  have h1:=(q38 hD (q61 hD r)).choose_spec
  have heq:(q38 hD (q61 hD r)).choose=q61 hD r :=
    q198 hD h1.1 r.property (q112 h1.2)
  exact congrArg Subtype.val heq
lemma q384 {D : ℕ} (hD:0< D) (x:Quot (@proper D)) :
    q166 hD (q157 hD x)=x:=by
  induction x using Quot.ind with
  | _ f =>
    show Quot.mk (@proper D) (q61 hD (q91 hD f))=Quot.mk (@proper D) f
    refine Quot.sound ?_
    have h1:=(q38 hD f).choose_spec
    have heq:q61 hD (q91 hD f)=(q38 hD f).choose :=
      Subtype.ext rfl
    rw [heq]
    exact q112 h1.2
theorem q388 (D : ℕ) (hD:0< D) :
    Nonempty (Quot (@proper D) ≃ Reduced D) :=
  ⟨{ toFun:=q157 hD
     invFun:=q166 hD
     left_inv:=q384 hD
     right_inv:=q383 hD }⟩
end q20
namespace q20
theorem q394 {D : ℕ} (hsq:Squarefree D) {a b c : ℤ}
    (hdisc:b^2-4*a*c = -(D : ℤ)):Int.gcd (Int.gcd a b) c=1:=by
  set g : ℕ := Int.gcd (Int.gcd a b) c with hgdef
  have hgab:(g : ℤ)∣(Int.gcd a b : ℤ):=by
    rw [hgdef]; exact Int.gcd_dvd_left _ _
  have hga:(g : ℤ)∣a:=hgab.trans (Int.gcd_dvd_left a b)
  have hgb:(g : ℤ)∣b:=hgab.trans (Int.gcd_dvd_right a b)
  have hgc:(g : ℤ)∣c:=by rw [hgdef]; exact Int.gcd_dvd_right _ _
  have hdvd:(g : ℤ)*g∣(D : ℤ):=by
    have h1:(g : ℤ)*g∣b^2:=by
      obtain ⟨m,hm⟩ := hgb
      exact ⟨m^2,by rw [hm]; ring⟩
    have h2:(g : ℤ)*g∣4*a*c:=by
      obtain ⟨m,hm⟩ := hga
      obtain ⟨n,hn⟩ := hgc
      exact ⟨4*m*n,by rw [hm,hn]; ring⟩
    have h3:(g : ℤ)*g∣b^2-4*a*c:=dvd_sub h1 h2
    rw [hdisc] at h3
    exact (Int.dvd_neg).mp h3
  have hgg:g*g∣D:=by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact hdvd
  exact Nat.isUnit_iff.mp (hsq g hgg)
theorem q403 {D : ℕ} (h3:D%4=3) {k a b c : ℤ} (hk:4*k-1=(D : ℤ))
    (hdisc:b^2-4*a*c = -(D : ℤ)) :
    ∃ t : ℤ,b=2*t+1∧a*c=t^2+t+k:=by
  have hbmod:b%2=1:=by
    have hb0:0≤ b%2:=Int.emod_nonneg b (by norm_num)
    have hb1:b%2< 2:=Int.emod_lt_of_pos b (by norm_num)
    rcases (by omega:b%2=0∨b%2=1) with h | h
    · exfalso
      have h2dvd:(2 : ℤ)∣b:=Int.dvd_of_emod_eq_zero h
      have h4dvd:(4 : ℤ)∣b^2:=by
        obtain ⟨m,hm⟩ := h2dvd
        exact ⟨m^2,by rw [hm]; ring⟩
      have h4D:(4 : ℤ)∣(D : ℤ):=by
        have hD:(D : ℤ)=4*a*c-b^2:=by linarith [hdisc]
        rw [hD]
        exact dvd_sub ⟨a*c,by ring⟩ h4dvd
      have hDm:(D : ℤ)%4=0:=Int.emod_eq_zero_of_dvd h4D
      have hcast':((D : ℤ)%4)=3:=by
        have h2:((D : ℤ)%4)=((D%4 : ℕ) : ℤ):=by simp
        rw [h2,h3]; norm_num
      rw [hDm] at hcast'
      norm_num at hcast'
    · exact h
  refine ⟨b/2,?_,?_⟩
  · have:=Int.ediv_mul_add_emod b 2
    rw [hbmod] at this
    linarith
  · have hb:b=2*(b/2)+1:=by
      have:=Int.ediv_mul_add_emod b 2
      rw [hbmod] at this
      linarith
    have h1:4*(a*c)=4*((b/2)^2+(b/2)+k):=by
      nlinarith [hdisc,hk,hb]
    exact mul_left_cancel₀ (by norm_num:(4 : ℤ)≠0) h1
end q20
def q28 (k : ℤ) (I:Ideal (q3 k)):Prop :=
  ∃ (d a t : ℤ),0< d∧0< a∧a∣t^2+t+k ∧
    ∀ z:q3 k,z∈I↔∃ x y : ℤ,z=⟨d*(a*x+t*y),d*y⟩
theorem q404 {D : ℕ} {k : ℤ} (hk:4*k-1=(D : ℤ)) (hD:0< D)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥):q28 k I:=by
  classical
  obtain ⟨z0,hz0I,hz0ne⟩ := (Submodule.ne_bot_iff I).mp hI
  have hex1:∃ n : ℕ,0< n∧((n : ℤ):q3 k)∈I:=by
    have hnorm:0< z0.norm:=q3.norm_pos hk hD hz0ne
    have hmem:((z0.norm : ℤ):q3 k)∈I:=by
      have h:=I.mul_mem_left z0.conj hz0I
      rwa [q3.q401] at h
    refine ⟨z0.norm.toNat,?_,?_⟩
    · omega
    · have hc:((z0.norm.toNat : ℕ) : ℤ)=z0.norm:=Int.toNat_of_nonneg (le_of_lt hnorm)
      rw [hc]; exact hmem
  set d1 : ℕ := Nat.find hex1 with hd1def
  have hd1pos:0< d1:=(Nat.find_spec hex1).1
  have hd1mem:((d1 : ℤ):q3 k)∈I:=(Nat.find_spec hex1).2
  have hd1min:∀ m : ℕ,0< m→ ((m : ℤ):q3 k)∈I→ d1≤ m:=by
    intro m hm hmem
    exact Nat.find_min' hex1 ⟨hm,hmem⟩
  have hd1Z:(0 : ℤ)< (d1 : ℤ):=by exact_mod_cast hd1pos
  have hS1:∀ x : ℤ,((x:q3 k)∈I)↔(d1 : ℤ)∣x:=by
    intro x
    constructor
    · intro hx
      have hdiv:=Int.mul_ediv_add_emod x (d1 : ℤ)
      set r : ℤ := x%(d1 : ℤ) with hr
      have hr0:0≤ r:=Int.emod_nonneg x (ne_of_gt hd1Z)
      have hrlt:r< (d1 : ℤ):=Int.emod_lt_of_pos x hd1Z
      have hqmem:(((x/(d1 : ℤ) : ℤ):q3 k)*((d1 : ℤ):q3 k))∈I :=
        I.mul_mem_left _ hd1mem
      have hrmem:(r:q3 k)∈I:=by
        have hsub:=I.sub_mem hx hqmem
        have heq:(x:q3 k)-(((x/(d1 : ℤ) : ℤ):q3 k)*((d1 : ℤ):q3 k))
            = (r:q3 k):=by
          apply q3.ext
          · simp only [q3.sub_x,q3.mul_x,q3.intCast_x,q3.intCast_y,hr]
            linear_combination -hdiv
          · simp only [q3.sub_y,q3.mul_y,q3.intCast_y,hr]
            ring
        rwa [heq] at hsub
      have hr_eq:r=0:=by
        by_contra hne
        have hpos:0< r:=by omega
        have hnat:0< r.natAbs:=by omega
        have hmemNat:((r.natAbs : ℤ):q3 k)∈I:=by
          have hc:((r.natAbs : ℕ) : ℤ)=r:=Int.natAbs_of_nonneg hr0
          rw [hc]; exact hrmem
        have:=hd1min r.natAbs hnat hmemNat
        omega
      rw [hr_eq] at hdiv
      exact ⟨x/(d1 : ℤ),by linarith⟩
    · intro hdvd
      obtain ⟨m,hm⟩ := hdvd
      have heq:((x : ℤ):q3 k)=((m : ℤ):q3 k)*((d1 : ℤ):q3 k):=by
        rw [hm,Int.cast_mul,mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hd1mem
  have hex2:∃ n : ℕ,0< n∧∃ x : ℤ,(⟨x,(n : ℤ)⟩ : q3 k)∈I:=by
    refine ⟨d1,hd1pos,0,?_⟩
    have heq:(⟨0,(d1 : ℤ)⟩ : q3 k)=((d1 : ℤ):q3 k)*⟨0,1⟩ := by
      apply q3.ext<;>simp [q3.mul_x,q3.mul_y]
    rw [heq]
    exact I.mul_mem_right _ hd1mem
  set d2 : ℕ := Nat.find hex2 with hd2def
  have hd2pos:0< d2:=(Nat.find_spec hex2).1
  obtain ⟨r,hrmem⟩ := (Nat.find_spec hex2).2
  have hd2min:∀ m : ℕ,0< m→ (∃ x : ℤ,(⟨x,(m : ℤ)⟩ : q3 k)∈I)→ d2≤ m:=by
    intro m hm hmem
    exact Nat.find_min' hex2 ⟨hm,hmem⟩
  have hd2Z:(0 : ℤ)< (d2 : ℤ):=by exact_mod_cast hd2pos
  have hS2:∀ y : ℤ,(∃ x : ℤ,(⟨x,y⟩ : q3 k)∈I)↔(d2 : ℤ)∣y:=by
    intro y
    constructor
    · rintro ⟨x,hx⟩
      have hdiv:=Int.mul_ediv_add_emod y (d2 : ℤ)
      set s : ℤ := y%(d2 : ℤ) with hs
      have hs0:0≤ s:=Int.emod_nonneg y (ne_of_gt hd2Z)
      have hslt:s< (d2 : ℤ):=Int.emod_lt_of_pos y hd2Z
      have hqmem:(((y/(d2 : ℤ) : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))∈I :=
        I.mul_mem_left _ hrmem
      have hs_mem:(⟨x-(y/(d2 : ℤ))*r,s⟩ : q3 k)∈I:=by
        have hsub:=I.sub_mem hx hqmem
        have heq:(⟨x,y⟩ : q3 k)-(((y/(d2 : ℤ) : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))
            = (⟨x-(y/(d2 : ℤ))*r,s⟩ : q3 k):=by
          apply q3.ext
          · simp only [q3.sub_x,q3.mul_x,q3.intCast_x,q3.intCast_y]
            ring
          · simp only [q3.sub_y,q3.mul_y,q3.intCast_x,q3.intCast_y,hs]
            linear_combination -hdiv
        rwa [heq] at hsub
      have hs_eq:s=0:=by
        by_contra hne
        have hpos:0< s:=by omega
        have hnat:0< s.natAbs:=by omega
        have hmemNat:(⟨x-(y/(d2 : ℤ))*r,(s.natAbs : ℤ)⟩ : q3 k)∈I:=by
          have hc:((s.natAbs : ℕ) : ℤ)=s:=Int.natAbs_of_nonneg hs0
          rw [hc]; exact hs_mem
        have:=hd2min s.natAbs hnat ⟨_,hmemNat⟩
        omega
      rw [hs_eq] at hdiv
      exact ⟨y/(d2 : ℤ),by linarith⟩
    · intro hdvd
      obtain ⟨m,hm⟩ := hdvd
      refine ⟨m*r,?_⟩
      have heq:(⟨m*r,y⟩ : q3 k)=((m : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k):=by
        apply q3.ext
        · simp [q3.mul_x,q3.mul_y]
        · simp [q3.mul_x,q3.mul_y,hm,mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hrmem
  have hd2dvd1:(d2 : ℤ)∣(d1 : ℤ):=by
    have hmem:(⟨0,(d1 : ℤ)⟩ : q3 k)∈I:=by
      have heq:(⟨0,(d1 : ℤ)⟩ : q3 k)=((d1 : ℤ):q3 k)*⟨0,1⟩ := by
        apply q3.ext<;>simp [q3.mul_x,q3.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hd1mem
    exact (hS2 (d1 : ℤ)).mp ⟨0,hmem⟩
  set a : ℤ := (d1 : ℤ)/(d2 : ℤ) with hadef
  have hd1eq:(d2 : ℤ)*a=(d1 : ℤ):=by
    have hdiv:=Int.mul_ediv_add_emod (d1 : ℤ) (d2 : ℤ)
    have hrem:(d1 : ℤ)%(d2 : ℤ)=0:=Int.emod_eq_zero_of_dvd hd2dvd1
    rw [hrem] at hdiv
    rw [hadef]
    linarith
  have hapos:0< a:=by nlinarith [hd1Z,hd2Z,hd1eq]
  have hd2r:(d2 : ℤ)∣r:=by
    have hmem:(⟨-(k*(d2 : ℤ)),r+(d2 : ℤ)⟩ : q3 k)∈I:=by
      have heq:(⟨-(k*(d2 : ℤ)),r+(d2 : ℤ)⟩ : q3 k)
          = (⟨r,(d2 : ℤ)⟩ : q3 k)*⟨0,1⟩ := by
        apply q3.ext<;>simp [q3.mul_x,q3.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hrmem
    have hdvd:(d2 : ℤ)∣r+(d2 : ℤ):=(hS2 _).mp ⟨_,hmem⟩
    have hdvd':(d2 : ℤ)∣(d2 : ℤ)+r:=by rw [add_comm]; exact hdvd
    exact (dvd_add_right (dvd_refl (d2 : ℤ))).mp hdvd'
  set t : ℤ := r/(d2 : ℤ) with htdef
  have hreq:r=(d2 : ℤ)*t:=by
    have hdiv:=Int.mul_ediv_add_emod r (d2 : ℤ)
    have hrem:r%(d2 : ℤ)=0:=Int.emod_eq_zero_of_dvd hd2r
    rw [hrem] at hdiv
    rw [htdef]
    linarith
  have hclass:∀ z:q3 k,z∈I↔∃ x y : ℤ,z=⟨(d2 : ℤ)*(a*x+t*y),(d2 : ℤ)*y⟩ := by
    intro z
    constructor
    · intro hz
      have hy:(d2 : ℤ)∣z.y:=(hS2 z.y).mp ⟨z.x,by simpa using hz⟩
      obtain ⟨y,hyeq⟩ := hy
      have hmem1:(((y : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))∈I :=
        I.mul_mem_left _ hrmem
      have hsub:=I.sub_mem hz hmem1
      have hz1:z-(((y : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))
          = (⟨z.x-y*r,0⟩ : q3 k):=by
        apply q3.ext
        · simp [q3.mul_x,q3.mul_y]
        · simp [q3.mul_x,q3.mul_y,hyeq]
          ring
      have hd1dvd:(d1 : ℤ)∣z.x-y*r:=by
        have hcast:((z.x-y*r : ℤ):q3 k)=⟨z.x-y*r,0⟩ := by apply q3.ext<;>simp
        have hmem2:((z.x-y*r : ℤ):q3 k)∈I:=by
          rw [hcast,← hz1]; exact hsub
        exact (hS1 _).mp hmem2
      obtain ⟨x,hxeq⟩ := hd1dvd
      refine ⟨x,y,?_⟩
      apply q3.ext
      · linear_combination hxeq+y*hreq-x*hd1eq
      · exact hyeq
    · rintro ⟨x,y,rfl⟩
      have hmem1:(((x : ℤ):q3 k)*((d1 : ℤ):q3 k))∈I :=
        I.mul_mem_left _ hd1mem
      have hmem2:(((y : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))∈I :=
        I.mul_mem_left _ hrmem
      have hsum:=I.add_mem hmem1 hmem2
      have heq:(((x : ℤ):q3 k)*((d1 : ℤ):q3 k)
            + ((y : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))
          = (⟨(d2 : ℤ)*(a*x+t*y),(d2 : ℤ)*y⟩ : q3 k):=by
        apply q3.ext
        · simp only [q3.add_x,q3.mul_x,q3.intCast_x,q3.intCast_y]
          linear_combination -x*hd1eq+y*hreq
        · simp only [q3.add_y,q3.mul_y,q3.intCast_x,q3.intCast_y]
          ring
      rwa [heq] at hsum
  have hadvd:a∣t^2+t+k:=by
    have hmem:(⟨-(d2 : ℤ)*(t^2+t+k),0⟩ : q3 k)∈I:=by
      have hb1:((⟨r,(d2 : ℤ)⟩ : q3 k)*⟨0,1⟩)∈I :=
        I.mul_mem_right _ hrmem
      have hb2:(((t+1 : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))∈I :=
        I.mul_mem_left _ hrmem
      have hsub:=I.sub_mem hb1 hb2
      have heq:((⟨r,(d2 : ℤ)⟩ : q3 k)*⟨0,1⟩
            - ((t+1 : ℤ):q3 k)*(⟨r,(d2 : ℤ)⟩ : q3 k))
          = (⟨-(d2 : ℤ)*(t^2+t+k),0⟩ : q3 k):=by
        apply q3.ext
        · simp only [q3.sub_x,q3.mul_x,q3.intCast_x,q3.intCast_y,hreq]
          ring
        · simp only [q3.sub_y,q3.mul_y,q3.intCast_x,q3.intCast_y,hreq]
          ring
      rwa [heq] at hsub
    have hcast2:((-(d2 : ℤ)*(t^2+t+k) : ℤ):q3 k) =
        ⟨-(d2 : ℤ)*(t^2+t+k),0⟩ := by
      apply q3.ext<;>simp only [q3.intCast_x,q3.intCast_y]
    have hd1dvd:(d1 : ℤ) ∣ -(d2 : ℤ)*(t^2+t+k):=(hS1 _).mp (by rwa [hcast2])
    have h1:(d2 : ℤ)*a∣(d2 : ℤ)*(-(t^2+t+k)):=by
      rw [hd1eq]
      have heq : -(d2 : ℤ)*(t^2+t+k)=(d2 : ℤ)*(-(t^2+t+k)):=by ring
      rw [heq] at hd1dvd
      exact hd1dvd
    have h2:a ∣ -(t^2+t+k):=(Int.mul_dvd_mul_iff_left (ne_of_gt hd2Z)).mp h1
    exact Int.dvd_neg.mp h2
  exact ⟨(d2 : ℤ),a,t,hd2Z,hapos,hadvd,hclass⟩
theorem q59 {R:Type*} [CommRing R] (c:R) (I:Ideal R) (z:R) :
    z∈Ideal.span {c}*I↔∃ w∈I,c*w=z:=by
  constructor
  · intro hz
    let S:Submodule R R :=
      { carrier:={z:R | ∃ w∈I,c*w=z}
        zero_mem':=⟨0,I.zero_mem,by rw [mul_zero]⟩
        add_mem':=by
          rintro p q ⟨wp,hwp,rfl⟩ ⟨wq,hwq,rfl⟩
          exact ⟨wp+wq,I.add_mem hwp hwq,by rw [mul_add]⟩
        smul_mem':=by
          rintro r p ⟨wp,hwp,rfl⟩
          exact ⟨r*wp,I.mul_mem_left r hwp,by rw [smul_eq_mul]; ring⟩ }
    have hle:Ideal.span {c}*I≤ S:=by
      rw [Ideal.mul_le]
      intro p hp q hq
      obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hp
      exact ⟨r*q,I.mul_mem_left r hq,by ring⟩
    exact hle hz
  · rintro ⟨w,hw,rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hw
theorem coeff_eq {D : ℕ} {k : ℤ} (h3:D%4=3) (hk:4*k-1=(D : ℤ))
    (f:q20.Form D) :
    f.val.2.1=2*((f.val.2.1-1)/2)+1 ∧
    f.val.1*f.val.2.2=((f.val.2.1-1)/2)^2+((f.val.2.1-1)/2)+k:=by
  obtain ⟨t,hbt,hac⟩ := q20.q403 h3 hk f.property.2.1
  have ht:(f.val.2.1-1)/2=t:=by
    rw [hbt]
    rw [show (2*t+1-1 : ℤ)=2*t by ring]
    exact Int.mul_ediv_cancel_left t (by norm_num:(2 : ℤ)≠0)
  exact ⟨by rw [ht,hbt],by rw [ht,hac]⟩
def q10 {D : ℕ} {k : ℤ} (h3:D%4=3) (hk:4*k-1=(D : ℤ))
    (f:q20.Form D):Ideal (q3 k) where
  carrier:={z:q3 k | ∃ x y : ℤ,z=⟨f.val.1*x+((f.val.2.1-1)/2)*y,y⟩}
  zero_mem':=⟨0,0,by apply q3.ext<;>simp⟩
  add_mem':=by
    rintro p q ⟨xp,yp,rfl⟩ ⟨xq,yq,rfl⟩
    exact ⟨xp+xq,yp+yq,by apply q3.ext<;>simp<;>ring⟩
  smul_mem':=by
    intro r z hz
    obtain ⟨x,y,rfl⟩ := hz
    obtain ⟨p,s⟩ := r
    obtain ⟨hbt,hac⟩ := coeff_eq h3 hk f
    refine ⟨p*x-s*((f.val.2.1-1)/2)*x-s*f.val.2.2*y,
            p*y+s*f.val.1*x+s*((f.val.2.1-1)/2)*y+s*y,?_⟩
    apply q3.ext
    · simp only [smul_eq_mul,q3.mul_x,q3.mul_y]
      linear_combination s*y*hac
    · simp only [smul_eq_mul,q3.mul_x,q3.mul_y]
      ring
theorem q102 {D : ℕ} {k : ℤ} (h3:D%4=3) (hk:4*k-1=(D : ℤ))
    (f:q20.Form D) (z:q3 k) :
    z∈q10 h3 hk f ↔
      ∃ x y : ℤ,z=⟨f.val.1*x+((f.val.2.1-1)/2)*y,y⟩ :=
  Iff.rfl
theorem q374 {D : ℕ} {k : ℤ} (h3:D%4=3) (hk:4*k-1=(D : ℤ))
    (f:q20.Form D):q10 h3 hk f ≠ ⊥ := by
  intro hbot
  have hmem:(⟨f.val.1,0⟩ : q3 k)∈q10 h3 hk f:=by
    rw [q102]
    exact ⟨1,0,by apply q3.ext<;>simp⟩
  rw [hbot] at hmem
  simp only [Submodule.mem_bot] at hmem
  have hx:f.val.1=0:=by
    have:=congrArg q3.x hmem
    simpa using this
  linarith [f.property.1]
theorem q345 {D : ℕ} {k : ℤ} (h3:D%4=3) (hk:4*k-1=(D : ℤ))
    {f g:q20.Form D} (hfg:q20.proper f g) :
    ∃ l m:q3 k,l≠0∧m≠0 ∧
      Ideal.span {l}*q10 h3 hk f=Ideal.span {m}*q10 h3 hk g:=by
  classical
  obtain ⟨u,v,w,zz,hdet,heval⟩ := hfg
  obtain ⟨hbtf,hacf⟩ := coeff_eq h3 hk f
  obtain ⟨hbtg,hacg⟩ := coeff_eq h3 hk g
  set tf : ℤ := (f.val.2.1-1)/2 with htf
  set tg : ℤ := (g.val.2.1-1)/2 with htg
  set α : q3 k:=⟨f.val.1,0⟩ with hα
  set β : q3 k:=⟨tf,1⟩ with hβ
  set α':q3 k:=⟨g.val.1,0⟩ with hα'
  set β':q3 k:=⟨tg,1⟩ with hβ'
  set α₁:q3 k:=u • α'+w • β' with hα₁
  set β₁:q3 k:=v • α'+zz • β' with hβ₁
  have hfcomb:∀ x y : ℤ,x • α + y • β = (⟨f.val.1*x+tf*y,y⟩ : q3 k):=by
    intro x y
    apply q3.ext <;>
      simp only [hα,hβ,q3.zsmul_x,q3.zsmul_y,q3.add_x,q3.add_y]<;>ring
  have hα'β':∀ X Y : ℤ,X • α'+Y • β'=(⟨g.val.1*X+tg*Y,Y⟩ : q3 k):=by
    intro X Y
    apply q3.ext <;>
      simp only [hα',hβ',q3.zsmul_x,q3.zsmul_y,q3.add_x,q3.add_y]<;>ring
  have hα₁β₁:∀ x y : ℤ,x • α₁+y • β₁ =
      (u*x+v*y) • α'+(w*x+zz*y) • β':=by
    intro x y
    rw [hα₁,hβ₁]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have hfcar:∀ z:q3 k,z∈q10 h3 hk f↔∃ x y : ℤ,z=x • α + y • β := by
    intro z
    rw [q102]
    constructor
    · rintro ⟨x,y,hxy⟩
      refine ⟨x,y,?_⟩
      rw [hxy,hfcomb x y,← htf]
    · rintro ⟨x,y,hxy⟩
      refine ⟨x,y,?_⟩
      rw [hxy,hfcomb x y,← htf]
  have hgcar:∀ z:q3 k,z∈q10 h3 hk g↔∃ x y : ℤ,z=x • α₁+y • β₁:=by
    intro z
    rw [q102]
    constructor
    · rintro ⟨X,Y,hXY⟩
      refine ⟨zz*X-v*Y,-w*X+u*Y,?_⟩
      have hXu:u*(zz*X-v*Y)+v*(-w*X+u*Y)=X:=by
        linear_combination X*hdet
      have hYw:w*(zz*X-v*Y)+zz*(-w*X+u*Y)=Y:=by
        linear_combination Y*hdet
      rw [hXY,hα₁β₁,hXu,hYw,hα'β' X Y,← htg]
    · rintro ⟨x,y,hxy⟩
      refine ⟨u*x+v*y,w*x+zz*y,?_⟩
      rw [hxy,hα₁β₁ x y,hα'β' (u*x+v*y) (w*x+zz*y),← htg]
  have hnorm:∀ X Y : ℤ,(X • α'+Y • β').norm=g.val.1*q20.evaluate g X Y:=by
    intro X Y
    rw [hα'β' X Y]
    simp only [q3.norm_x,q20.evaluate]
    linear_combination -g.val.1*X*Y*hbtg-Y^2*hacg
  have hnorm2:∀ x y : ℤ,(x • α₁+y • β₁).norm=g.val.1*q20.evaluate f x y:=by
    intro x y
    rw [hα₁β₁ x y,hnorm (u*x+v*y) (w*x+zz*y),← heval x y]
  have hα₁norm : α₁.norm=g.val.1*f.val.1:=by
    have h:(1 : ℤ) • α₁+(0 : ℤ) • β₁ = α₁:=by simp
    rw [← h,hnorm2 1 0]
    simp only [q20.evaluate]
    ring
  have hβ₁norm : β₁.norm=g.val.1*f.val.2.2:=by
    have h:(0 : ℤ) • α₁+(1 : ℤ) • β₁ = β₁:=by simp
    rw [← h,hnorm2 0 1]
    simp only [q20.evaluate]
    ring
  have hsum_norm:(α₁ + β₁).norm=g.val.1*q20.evaluate f 1 1:=by
    have h:(1 : ℤ) • α₁+(1 : ℤ) • β₁ = α₁ + β₁:=by simp
    rw [← h,hnorm2 1 1]
  have hiii : α₁ * α₁.conj = α' * α := by
    rw [q3.mul_conj,hα₁norm,hα',hα]
    apply q3.ext<;>simp [q3.mul_x,q3.mul_y]
  have hdet_y:(β₁ * α₁.conj).y=g.val.1:=by
    rw [q3.q432,hα₁,hβ₁,q3.q145 u v w zz α' β',hdet,one_mul]
    simp [q3.det_apply,hα',hβ']
  have hiv : β₁ * α₁.conj = α' * β := by
    apply q3.ext
    · rw [show (α' * β).x=g.val.1*tf from by
            rw [hα',hβ]; simp only [q3.mul_x,q3.mul_y]; ring]
      have hxy:=q3.q344 α₁ β₁
      rw [hdet_y,hsum_norm,hα₁norm,hβ₁norm] at hxy
      have hE:q20.evaluate f 1 1=f.val.1+f.val.2.1+f.val.2.2:=by
        simp only [q20.evaluate]; ring
      rw [hE,hbtf] at hxy
      linarith
    · rw [hdet_y,hα',hβ]; simp only [q3.mul_x,q3.mul_y]; ring
  refine ⟨α',α₁.conj,?_,?_,?_⟩
  · intro h
    have:g.val.1=0:=by simpa [hα'] using congrArg q3.x h
    linarith [g.property.1]
  · intro hconj
    have hα₁0 : α₁=0:=by
      have h1 : α₁.x + α₁.y=0:=by
        have:=congrArg q3.x hconj
        simpa [q3.conj] using this
      have h2 : α₁.y=0:=by
        have:=congrArg q3.y hconj
        simpa [q3.conj] using this
      apply q3.ext<;>simp only [q3.zero_x,q3.zero_y]
      · linarith [h1,h2]
      · exact h2
    have hnorm0 : α₁.norm=0:=by rw [hα₁0]; simp [q3.norm]
    rw [hα₁norm] at hnorm0
    nlinarith [f.property.1,g.property.1,hnorm0]
  · have hkey:∀ x y : ℤ,α₁.conj*(x • α₁+y • β₁) = α'*(x • α + y • β):=by
      intro x y
      have h1 : α₁.conj * α₁ = α' * α := by rw [mul_comm α₁.conj α₁]; exact hiii
      have h2 : α₁.conj * β₁ = α' * β := by rw [mul_comm α₁.conj β₁]; exact hiv
      simp only [zsmul_eq_mul]
      linear_combination (x:q3 k)*h1+(y:q3 k)*h2
    ext q
    rw [q59,q59]
    constructor
    · rintro ⟨wf,hwf,hwfq⟩
      rw [hfcar] at hwf
      obtain ⟨x,y,rfl⟩ := hwf
      refine ⟨x • α₁+y • β₁,?_,?_⟩
      · rw [hgcar]; exact ⟨x,y,rfl⟩
      · rw [hkey x y]; exact hwfq
    · rintro ⟨wg,hwg,hwgq⟩
      rw [hgcar] at hwg
      obtain ⟨x,y,rfl⟩ := hwg
      refine ⟨x • α + y • β,?_,?_⟩
      · rw [hfcar]; exact ⟨x,y,rfl⟩
      · rw [← hkey x y]; exact hwgq
section ClassGroupEquiv
open q20
theorem q375 {D : ℕ} (h3:D%4=3) {k a b c : ℤ} (hk:4*k-1=(D : ℤ))
    (hdisc:b^2-4*a*c = -(D : ℤ)) :
    b=2*((b-1)/2)+1∧a*c=((b-1)/2)^2+((b-1)/2)+k:=by
  have hodd:Odd b:=by
    rw [Int.not_even_iff_odd.symm]
    intro hev
    obtain ⟨m,rfl⟩ := hev
    have h4:(4 : ℤ)∣(D : ℤ):=by
      have:(D : ℤ)=4*(a*c-m^2):=by nlinarith [hdisc]
      exact ⟨a*c-m^2,by rw [this]⟩
    have h0:D%4=0:=by
      have:=Int.emod_eq_zero_of_dvd h4
      omega
    omega
  obtain ⟨m,hm⟩ := hodd
  have hb2:(2 : ℤ)∣(b-1):=⟨m,by omega⟩
  have hbt:b=2*((b-1)/2)+1:=by
    have:=Int.ediv_mul_cancel hb2
    omega
  refine ⟨hbt,?_⟩
  nlinarith [hdisc,hk,hbt]
structure q11 (k : ℤ) (I:Ideal (q3 k)) where
  d : ℤ
  a : ℤ
  t : ℤ
  hd:0< d
  ha:0< a
  hdiv:a∣t^2+t+k
  hmem:∀ z:q3 k,z∈I↔∃ x y : ℤ,z=⟨d*(a*x+t*y),d*y⟩
noncomputable def q11.of {k : ℤ} {I:Ideal (q3 k)} (h:q28 k I) :
    q11 k I :=
  let hspec:=Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨Classical.choose h,
   Classical.choose (Classical.choose_spec h),
   Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
   hspec.1,hspec.2.1,hspec.2.2.1,hspec.2.2.2⟩
variable {D : ℕ} {k : ℤ}
noncomputable def q93 (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) : ℤ :=
  ((q11.of (hHNF I hI)).t^2+(q11.of (hHNF I hI)).t+k)/(q11.of (hHNF I hI)).a
theorem q256 (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q11.of (hHNF I hI)).a*q93 hHNF I hI =
      (q11.of (hHNF I hI)).t^2+(q11.of (hHNF I hI)).t+k:=by
  rw [q93,mul_comm]
  exact Int.ediv_mul_cancel (q11.of (hHNF I hI)).hdiv
noncomputable def q31
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥):Form D :=
  ⟨((q11.of (hHNF I hI)).a,2*(q11.of (hHNF I hI)).t+1,q93 hHNF I hI),by
    have hc:=q256 hHNF I hI
    have hdisc:(2*(q11.of (hHNF I hI)).t+1)^2 -
        4*(q11.of (hHNF I hI)).a*q93 hHNF I hI = -(D : ℤ):=by
      nlinarith [hc,hk]
    exact ⟨(q11.of (hHNF I hI)).ha,hdisc,hAutoPrim _ _ _ hdisc⟩⟩
@[simp] theorem hnfForm_val₁ {D : ℕ} {k : ℤ}
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q31 hAutoPrim hk hHNF I hI).val.1=(q11.of (hHNF I hI)).a:=rfl
@[simp] theorem hnfForm_val₂₁ {D : ℕ} {k : ℤ}
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q31 hAutoPrim hk hHNF I hI).val.2.1=2*(q11.of (hHNF I hI)).t+1:=rfl
@[simp] theorem hnfForm_val₂₂ {D : ℕ} {k : ℤ}
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q31 hAutoPrim hk hHNF I hI).val.2.2=q93 hHNF I hI:=rfl
noncomputable def q17
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥):q3 k :=
  ⟨(q11.of (hHNF I hI)).d*(q11.of (hHNF I hI)).a,0⟩
noncomputable def q18
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥):q3 k :=
  ⟨(q11.of (hHNF I hI)).d*(q11.of (hHNF I hI)).t,(q11.of (hHNF I hI)).d⟩
@[simp] theorem hnfAlpha_x
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q17 hHNF I hI).x=(q11.of (hHNF I hI)).d*(q11.of (hHNF I hI)).a:=rfl
@[simp] theorem hnfAlpha_y
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q17 hHNF I hI).y=0:=rfl
@[simp] theorem hnfBeta_x
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q18 hHNF I hI).x=(q11.of (hHNF I hI)).d*(q11.of (hHNF I hI)).t:=rfl
@[simp] theorem hnfBeta_y
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    (q18 hHNF I hI).y=(q11.of (hHNF I hI)).d:=rfl
theorem q178 (t : ℤ):(2*t+1-1)/2=t:=by
  have h:(2 : ℤ)*t+1-1=2*t:=by ring
  rw [h,Int.mul_ediv_cancel_left t (show (2 : ℤ)≠0 by norm_num)]
theorem q151
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    0< q3.det (q17 hHNF I hI) (q18 hHNF I hI):=by
  have hd:0< (q11.of (hHNF I hI)).d:=(q11.of (hHNF I hI)).hd
  have ha:0< (q11.of (hHNF I hI)).a:=(q11.of (hHNF I hI)).ha
  have hdet:q3.det (q17 hHNF I hI) (q18 hHNF I hI)
      = (q11.of (hHNF I hI)).d*(q11.of (hHNF I hI)).a
        * (q11.of (hHNF I hI)).d:=by
    simp [q3.det_apply]
  rw [hdet]
  exact mul_pos (mul_pos hd ha) hd
theorem q76
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) (z:q3 k) :
    z∈I↔∃ x y : ℤ,z=x • q17 hHNF I hI+y • q18 hHNF I hI:=by
  rw [(q11.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,by apply q3.ext<;>simp<;>ring⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,by apply q3.ext<;>simp<;>ring⟩
theorem q163
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) (x y : ℤ) :
    (x • q17 hHNF I hI+y • q18 hHNF I hI).norm
      = q3.det (q17 hHNF I hI) (q18 hHNF I hI)
        * evaluate (q31 hAutoPrim hk hHNF I hI) x y:=by
  have hc:=q256 hHNF I hI
  simp only [q3.norm_x,q3.det_apply,q3.zsmul_x,q3.zsmul_y,
    q3.add_x,q3.add_y,hnfAlpha_x,hnfAlpha_y,hnfBeta_x,hnfBeta_y,
    hnfForm_val₁,hnfForm_val₂₁,hnfForm_val₂₂,evaluate]
  linear_combination -((q11.of (hHNF I hI)).d^2*y^2)*hc
theorem q193 {D : ℕ} {k : ℤ}
    (α₁ β₁ α₂ β₂:q3 k) (f₁ f₂:Form D)
    (hd1:0< q3.det α₁ β₁) (hd2:0< q3.det α₂ β₂)
    (hn1:∀ x y : ℤ,(x • α₁+y • β₁).norm=q3.det α₁ β₁*evaluate f₁ x y)
    (hn2:∀ x y : ℤ,(x • α₂+y • β₂).norm=q3.det α₂ β₂*evaluate f₂ x y)
    (h12:∀ x y : ℤ,∃ X Y : ℤ,x • α₁+y • β₁=X • α₂+Y • β₂)
    (h21:∀ X Y : ℤ,∃ x y : ℤ,X • α₂+Y • β₂=x • α₁+y • β₁) :
    proper f₁ f₂:=by
  obtain ⟨u,w,huw⟩ := h12 1 0
  obtain ⟨v,z,hvz⟩ := h12 0 1
  obtain ⟨u',w',hu'w'⟩ := h21 1 0
  obtain ⟨v',z',hv'z'⟩ := h21 0 1
  have hα₁ : α₁=u • α₂+w • β₂:=by simpa using huw
  have hβ₁ : β₁=v • α₂+z • β₂:=by simpa using hvz
  have hα₂ : α₂=u' • α₁+w' • β₁:=by simpa using hu'w'
  have hβ₂ : β₂=v' • α₁+z' • β₁:=by simpa using hv'z'
  have e1:q3.det α₁ β₁=(u*z-v*w)*q3.det α₂ β₂:=by
    rw [hα₁,hβ₁]
    exact q3.q145 u v w z α₂ β₂
  have e2:q3.det α₂ β₂=(u'*z'-v'*w')*q3.det α₁ β₁:=by
    rw [hα₂,hβ₂]
    exact q3.q145 u' v' w' z' α₁ β₁
  have hs:u*z-v*w=1:=by
    have hpos:0< u*z-v*w :=
      pos_of_mul_pos_left (e1 ▸ hd1) (le_of_lt hd2)
    have hprod:(u*z-v*w)*(u'*z'-v'*w')=1:=by
      have h12':((u*z-v*w)*(u'*z'-v'*w'))*q3.det α₁ β₁ =
          1*q3.det α₁ β₁:=by
        linear_combination -e1-(u*z-v*w)*e2
      exact mul_right_cancel₀ (ne_of_gt hd1) h12'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h<;>omega
  have hdet:q3.det α₁ β₁=q3.det α₂ β₂:=by
    rw [hs] at e1
    simpa using e1
  refine ⟨u,v,w,z,hs,?_⟩
  intro x y
  have hlin:x • α₁+y • β₁=(x*u+y*v) • α₂+(x*w+y*z) • β₂:=by
    rw [hα₁,hβ₁]
    apply q3.ext<;>simp<;>ring
  have h1:=hn1 x y
  have h2:=hn2 (x*u+y*v) (x*w+y*z)
  rw [hlin] at h1
  rw [hdet] at h1
  have heq:q3.det α₂ β₂*evaluate f₁ x y
      = q3.det α₂ β₂*evaluate f₂ (x*u+y*v) (x*w+y*z):=by
    rw [← h1,h2]
  have hc:=mul_left_cancel₀ (ne_of_gt hd2) heq
  rw [show x*u+y*v=u*x+v*y by ring,
      show x*w+y*z=w*x+z*y by ring] at hc
  exact hc
theorem q346 {D : ℕ} {k : ℤ} [IsDedekindDomain (q3 k)]
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ)) (hD:0< D)
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (I J:nonZeroDivisors (Ideal (q3 k)))
    (h:ClassGroup.mk0 I=ClassGroup.mk0 J) :
    proper (q31 hAutoPrim hk hHNF (I:Ideal (q3 k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2))
      (q31 hAutoPrim hk hHNF (J:Ideal (q3 k)) (mem_nonZeroDivisors_iff_ne_zero.mp J.2)):=by
  have hI:(I:Ideal (q3 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hJ:(J:Ideal (q3 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  obtain ⟨l,m,hl,hm,hspan⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hLn:0< l.norm:=q3.norm_pos hk hD hl
  have hMn:0< m.norm:=q3.norm_pos hk hD hm
  have hd1:0< q3.det (l*q17 hHNF (I:Ideal (q3 k)) hI)
      (l*q18 hHNF (I:Ideal (q3 k)) hI):=by
    rw [q3.q109]
    exact mul_pos hLn (q151 hHNF (I:Ideal (q3 k)) hI)
  have hd2:0< q3.det (m*q17 hHNF (J:Ideal (q3 k)) hJ)
      (m*q18 hHNF (J:Ideal (q3 k)) hJ):=by
    rw [q3.q109]
    exact mul_pos hMn (q151 hHNF (J:Ideal (q3 k)) hJ)
  have hL:∀ x y : ℤ,x • (l*q17 hHNF (I:Ideal (q3 k)) hI)
      + y • (l*q18 hHNF (I:Ideal (q3 k)) hI)
      = l*(x • q17 hHNF (I:Ideal (q3 k)) hI
        + y • q18 hHNF (I:Ideal (q3 k)) hI):=by
    intro x y; apply q3.ext<;>simp<;>ring
  have hM:∀ x y : ℤ,x • (m*q17 hHNF (J:Ideal (q3 k)) hJ)
      + y • (m*q18 hHNF (J:Ideal (q3 k)) hJ)
      = m*(x • q17 hHNF (J:Ideal (q3 k)) hJ
        + y • q18 hHNF (J:Ideal (q3 k)) hJ):=by
    intro x y; apply q3.ext<;>simp<;>ring
  have hn1:∀ x y : ℤ,
      (x • (l*q17 hHNF (I:Ideal (q3 k)) hI)
        + y • (l*q18 hHNF (I:Ideal (q3 k)) hI)).norm
      = q3.det (l*q17 hHNF (I:Ideal (q3 k)) hI)
          (l*q18 hHNF (I:Ideal (q3 k)) hI)
        * evaluate (q31 hAutoPrim hk hHNF (I:Ideal (q3 k)) hI) x y:=by
    intro x y
    rw [hL x y,q3.norm_mul,q163 hAutoPrim hk hHNF (I:Ideal (q3 k)) hI x y,
      q3.q109]
    ring
  have hn2:∀ x y : ℤ,
      (x • (m*q17 hHNF (J:Ideal (q3 k)) hJ)
        + y • (m*q18 hHNF (J:Ideal (q3 k)) hJ)).norm
      = q3.det (m*q17 hHNF (J:Ideal (q3 k)) hJ)
          (m*q18 hHNF (J:Ideal (q3 k)) hJ)
        * evaluate (q31 hAutoPrim hk hHNF (J:Ideal (q3 k)) hJ) x y:=by
    intro x y
    rw [hM x y,q3.norm_mul,q163 hAutoPrim hk hHNF (J:Ideal (q3 k)) hJ x y,
      q3.q109]
    ring
  have h12:∀ x y : ℤ,∃ X Y : ℤ,
      x • (l*q17 hHNF (I:Ideal (q3 k)) hI)
        + y • (l*q18 hHNF (I:Ideal (q3 k)) hI)
      = X • (m*q17 hHNF (J:Ideal (q3 k)) hJ)
        + Y • (m*q18 hHNF (J:Ideal (q3 k)) hJ):=by
    intro x y
    have hwI:x • q17 hHNF (I:Ideal (q3 k)) hI
        + y • q18 hHNF (I:Ideal (q3 k)) hI∈(I:Ideal (q3 k)) :=
      (q76 hHNF (I:Ideal (q3 k)) hI _).mpr ⟨x,y,rfl⟩
    have hmem1:l*(x • q17 hHNF (I:Ideal (q3 k)) hI
        + y • q18 hHNF (I:Ideal (q3 k)) hI) ∈
        Ideal.span {l}*(I:Ideal (q3 k)) :=
      (q59 l (I:Ideal (q3 k)) _).mpr ⟨_,hwI,rfl⟩
    rw [hspan] at hmem1
    obtain ⟨w,hwJ,hweq⟩ := (q59 m (J:Ideal (q3 k)) _).mp hmem1
    obtain ⟨X,Y,hXY⟩ := (q76 hHNF (J:Ideal (q3 k)) hJ w).mp hwJ
    refine ⟨X,Y,?_⟩
    rw [hL x y,← hweq,hXY]
    apply q3.ext<;>simp<;>ring
  have h21:∀ X Y : ℤ,∃ x y : ℤ,
      X • (m*q17 hHNF (J:Ideal (q3 k)) hJ)
        + Y • (m*q18 hHNF (J:Ideal (q3 k)) hJ)
      = x • (l*q17 hHNF (I:Ideal (q3 k)) hI)
        + y • (l*q18 hHNF (I:Ideal (q3 k)) hI):=by
    intro X Y
    have hwJ:X • q17 hHNF (J:Ideal (q3 k)) hJ
        + Y • q18 hHNF (J:Ideal (q3 k)) hJ∈(J:Ideal (q3 k)) :=
      (q76 hHNF (J:Ideal (q3 k)) hJ _).mpr ⟨X,Y,rfl⟩
    have hmem2:m*(X • q17 hHNF (J:Ideal (q3 k)) hJ
        + Y • q18 hHNF (J:Ideal (q3 k)) hJ) ∈
        Ideal.span {m}*(J:Ideal (q3 k)) :=
      (q59 m (J:Ideal (q3 k)) _).mpr ⟨_,hwJ,rfl⟩
    rw [← hspan] at hmem2
    obtain ⟨w,hwI,hweq⟩ := (q59 l (I:Ideal (q3 k)) _).mp hmem2
    obtain ⟨x,y,hxy⟩ := (q76 hHNF (I:Ideal (q3 k)) hI w).mp hwI
    refine ⟨x,y,?_⟩
    rw [hM X Y,← hweq,hxy]
    apply q3.ext<;>simp<;>ring
  exact q193
    (l*q17 hHNF (I:Ideal (q3 k)) hI) (l*q18 hHNF (I:Ideal (q3 k)) hI)
    (m*q17 hHNF (J:Ideal (q3 k)) hJ) (m*q18 hHNF (J:Ideal (q3 k)) hJ)
    (q31 hAutoPrim hk hHNF (I:Ideal (q3 k)) hI)
    (q31 hAutoPrim hk hHNF (J:Ideal (q3 k)) hJ)
    hd1 hd2 hn1 hn2 h12 h21
theorem q362 {D : ℕ} {k : ℤ}
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hk:4*k-1=(D : ℤ))
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (q10:Form D→ Ideal (q3 k))
    (hFormMem:∀ (f:Form D) (z:q3 k),
      z∈q10 f↔∃ x y : ℤ,z=⟨f.val.1*x+((f.val.2.1-1)/2)*y,y⟩)
    (I:Ideal (q3 k)) (hI:I ≠ ⊥) :
    Ideal.span {(⟨(q11.of (hHNF I hI)).d,0⟩ : q3 k)}
      * q10 (q31 hAutoPrim hk hHNF I hI)=I:=by
  ext z
  rw [q59,(q11.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨w,hw,hzw⟩
    obtain ⟨x,y,hxy⟩ := (hFormMem _ w).mp hw
    refine ⟨x,y,?_⟩
    rw [← hzw,hxy]
    apply q3.ext<;>simp only [q3.mul_x,q3.mul_y,hnfForm_val₁,hnfForm_val₂₁,
      q178]<;>ring
  · rintro ⟨x,y,hxy⟩
    refine ⟨(⟨(q11.of (hHNF I hI)).a*x+(q11.of (hHNF I hI)).t*y,y⟩ : q3 k),
      (hFormMem _ _).mpr ⟨x,y,?_⟩,?_⟩
    · apply q3.ext<;>simp only [hnfForm_val₁,hnfForm_val₂₁,
        q178]
    · rw [hxy]
      apply q3.ext<;>simp only [q3.mul_x,q3.mul_y]<;>ring
theorem q283
    (D : ℕ) (_hsq:Squarefree D) (h3:D%4=3) (k : ℤ) (hk:4*k-1=(D : ℤ))
    [IsDedekindDomain (q3 k)]
    (hAutoPrim:∀ a b c : ℤ,b^2-4*a*c = -(D : ℤ)→ Int.gcd (Int.gcd a b) c=1)
    (hHNF:∀ I:Ideal (q3 k),I ≠ ⊥ → q28 k I)
    (q10:Form D→ Ideal (q3 k))
    (hFormMem:∀ (f:Form D) (z:q3 k),z∈q10 f↔∃ x y : ℤ,z=⟨f.val.1*x+((f.val.2.1-1)/2)*y,y⟩)
    (hFormNeBot:∀ f:Form D,q10 f ≠ ⊥)
    (hProperFwd:∀ f g:Form D,proper f g→ ∃ l m:q3 k,l≠0∧m≠0∧Ideal.span {l}*q10 f=Ideal.span {m}*q10 g) :
    Nonempty (ClassGroup (q3 k) ≃ Quot (@proper D)):=by
  have hD:0< D:=by omega
  have hsurj:Function.Surjective (ClassGroup.mk0:nonZeroDivisors (Ideal (q3 k))→ ClassGroup (q3 k)) :=
    ClassGroup.mk0_surjective
  let toFun:ClassGroup (q3 k)→ Quot (@proper D):=fun C =>
    Quot.mk (@proper D)
      (q31 hAutoPrim hk hHNF (Classical.choose (hsurj C)).1
        (mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (hsurj C)).2))
  let invFun:Quot (@proper D)→ ClassGroup (q3 k) :=
    Quot.lift
      (fun f:Form D=>ClassGroup.mk0 ⟨q10 f,mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩)
      (by
        intro f g hfg
        obtain ⟨l,m,hl,hm,hspan⟩ := hProperFwd f g hfg
        exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨l,m,hl,hm,hspan⟩)
  have invFun_mk:∀ f:Form D,invFun (Quot.mk (@proper D) f) =
      ClassGroup.mk0 ⟨q10 f,mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩ := fun f=>rfl
  have toFun_mk0:∀ I:nonZeroDivisors (Ideal (q3 k)),toFun (ClassGroup.mk0 I) =
      Quot.mk (@proper D)
        (q31 hAutoPrim hk hHNF (I:Ideal (q3 k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2)):=by
    intro I
    have hspec:=Classical.choose_spec (hsurj (ClassGroup.mk0 I))
    exact Quot.sound (q346 hAutoPrim hk hD hHNF
      (Classical.choose (hsurj (ClassGroup.mk0 I))) I hspec)
  have left_inv:Function.LeftInverse invFun toFun:=by
    intro C
    obtain ⟨I,hImk⟩ := hsurj C
    rw [← hImk,toFun_mk0 I,invFun_mk]
    have hI:(I:Ideal (q3 k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    refine ClassGroup.mk0_eq_mk0_iff.mpr
      ⟨(⟨(q11.of (hHNF (I:Ideal (q3 k)) hI)).d,0⟩ : q3 k),1,?_,one_ne_zero,?_⟩
    · intro hzero
      have hx:(q11.of (hHNF (I:Ideal (q3 k)) hI)).d=0:=by
        have hxc:=congrArg q3.x hzero
        simpa using hxc
      exact absurd hx (ne_of_gt (q11.of (hHNF (I:Ideal (q3 k)) hI)).hd)
    · rw [q362 hAutoPrim hk hHNF q10 hFormMem (I:Ideal (q3 k)) hI,
          Ideal.span_singleton_one,Ideal.top_mul]
  have right_inv:Function.RightInverse invFun toFun:=by
    intro q
    induction q using Quot.ind with
    | _ f =>
      rw [invFun_mk f,toFun_mk0 ⟨q10 f,mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩]
      apply Quot.sound
      have hIf:(q10 f) ≠ ⊥ :=
        mem_nonZeroDivisors_iff_ne_zero.mp (mem_nonZeroDivisors_of_ne_zero (hFormNeBot f))
      show proper (q31 hAutoPrim hk hHNF (q10 f) hIf) f
      have hb:=q375 h3 hk f.property.2.1
      have hd1:0< q3.det (q17 hHNF (q10 f) hIf)
          (q18 hHNF (q10 f) hIf):=q151 hHNF (q10 f) hIf
      have hd2:0< q3.det (⟨f.val.1,0⟩ : q3 k)
          (⟨(f.val.2.1-1)/2,1⟩ : q3 k):=by
        simpa [q3.det_apply] using f.property.1
      have hn1:∀ x y : ℤ,
          (x • q17 hHNF (q10 f) hIf+y • q18 hHNF (q10 f) hIf).norm
          = q3.det (q17 hHNF (q10 f) hIf) (q18 hHNF (q10 f) hIf)
            * evaluate (q31 hAutoPrim hk hHNF (q10 f) hIf) x y:=fun x y =>
        q163 hAutoPrim hk hHNF (q10 f) hIf x y
      have hn2:∀ x y : ℤ,
          (x • (⟨f.val.1,0⟩ : q3 k)+y • (⟨(f.val.2.1-1)/2,1⟩ : q3 k)).norm
          = q3.det (⟨f.val.1,0⟩ : q3 k) (⟨(f.val.2.1-1)/2,1⟩ : q3 k)
            * evaluate f x y:=by
        intro x y
        simp only [q3.norm_x,q3.det_apply,q3.zsmul_x,q3.zsmul_y,
          q3.add_x,q3.add_y,evaluate]
        linear_combination -(f.val.1*x*y)*hb.1-y^2*hb.2
      have h12:∀ x y : ℤ,∃ X Y : ℤ,
          x • q17 hHNF (q10 f) hIf+y • q18 hHNF (q10 f) hIf
          = X • (⟨f.val.1,0⟩ : q3 k)+Y • (⟨(f.val.2.1-1)/2,1⟩ : q3 k):=by
        intro x y
        have hmem:x • q17 hHNF (q10 f) hIf
            + y • q18 hHNF (q10 f) hIf∈q10 f :=
          (q76 hHNF (q10 f) hIf _).mpr ⟨x,y,rfl⟩
        obtain ⟨X,Y,hXY⟩ := (hFormMem f _).mp hmem
        refine ⟨X,Y,?_⟩
        rw [hXY]
        apply q3.ext<;>simp<;>ring
      have h21:∀ X Y : ℤ,∃ x y : ℤ,
          X • (⟨f.val.1,0⟩ : q3 k)+Y • (⟨(f.val.2.1-1)/2,1⟩ : q3 k)
          = x • q17 hHNF (q10 f) hIf+y • q18 hHNF (q10 f) hIf:=by
        intro X Y
        have hmem:X • (⟨f.val.1,0⟩ : q3 k)
            + Y • (⟨(f.val.2.1-1)/2,1⟩ : q3 k)∈q10 f :=
          (hFormMem f _).mpr ⟨X,Y,by apply q3.ext<;>simp<;>ring⟩
        obtain ⟨x,y,hxy⟩ := (q76 hHNF (q10 f) hIf _).mp hmem
        exact ⟨x,y,hxy⟩
      exact q193
        (q17 hHNF (q10 f) hIf) (q18 hHNF (q10 f) hIf)
        (⟨f.val.1,0⟩ : q3 k) (⟨(f.val.2.1-1)/2,1⟩ : q3 k)
        (q31 hAutoPrim hk hHNF (q10 f) hIf) f
        hd1 hd2 hn1 hn2 h12 h21
  exact ⟨{ toFun:=toFun,invFun:=invFun,left_inv:=left_inv,right_inv:=right_inv }⟩
end ClassGroupEquiv
open Polynomial
open scoped NumberField
section Aux
variable (D : ℕ) (hsq:Squarefree D) (h3:D%4=3)
  [Fact (Irreducible (X^2+C (D : ℚ)))]
noncomputable abbrev q4:Type:=AdjoinRoot (X^2+C (D : ℚ))
noncomputable abbrev q32:q4 D:=AdjoinRoot.root (X^2+C (D : ℚ))
theorem q110:q32 D^2 = -(D:q4 D):=by
  have h:=AdjoinRoot.eval₂_root (X^2+C (D : ℚ) : ℚ[X])
  rw [Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa [map_natCast] using h
noncomputable abbrev q21:q4 D:=(1+q32 D)/2
theorem q141:(2:q4 D)*q21 D=1+q32 D:=by
  rw [q21]; field_simp
theorem q231 (k : ℤ) (hk:4*k=(D : ℤ)+1) :
    q21 D^2=q21 D-(k:q4 D):=by
  have hδ := q110 D
  have h2ω := q141 D
  have h4k:(4:q4 D)*(k:q4 D)=(D:q4 D)+1:=by
    have h:((4*k : ℤ):q4 D)=(((D : ℤ)+1 : ℤ):q4 D):=by rw [hk]
    push_cast at h ⊢
    exact h
  have key:(4:q4 D)*(q21 D^2-q21 D+(k:q4 D))=0:=by
    have e1:(4:q4 D)*q21 D^2=(1+q32 D)^2:=by
      rw [← h2ω]; ring
    have e2:(4:q4 D)*q21 D=2*(1+q32 D):=by
      rw [← h2ω]; ring
    linear_combination e1-e2+h4k+hδ
  have hzero:q21 D^2-q21 D+(k:q4 D)=0:=by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (by norm_num)
    · exact h
  linear_combination hzero
theorem q363 (k : ℤ) (hk:4*k=(D : ℤ)+1) :
    IsIntegral ℤ (q21 D):=by
  refine ⟨X^2-X+C k,?_,?_⟩
  · monicity!
  · have h:=q231 D k hk
    simp only [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C]
    have hg:(algebraMap ℤ (q4 D)) k=(k:q4 D) :=
      map_intCast (algebraMap ℤ (q4 D)) k
    rw [hg]
    linear_combination h
noncomputable def q463 (k : ℤ) (hk:4*k=(D : ℤ)+1) :
    q3 k →+* 𝓞 (q4 D) where
  toFun z :=
    ⟨(z.x:q4 D)+(z.y:q4 D)*q21 D,
      IsIntegral.add (isIntegral_intCast z.x)
        (IsIntegral.mul (isIntegral_intCast z.y) (q363 D k hk))⟩
  map_one':=by
    apply Subtype.ext
    change ((1:q3 k).x:q4 D)+((1:q3 k).y:q4 D)*q21 D=1
    simp
  map_mul' z w:=by
    apply Subtype.ext
    change ((z*w).x:q4 D)+((z*w).y:q4 D)*q21 D =
      ((z.x:q4 D)+(z.y:q4 D)*q21 D) *
      ((w.x:q4 D)+(w.y:q4 D)*q21 D)
    simp only [q3.mul_x,q3.mul_y]
    push_cast
    linear_combination -(z.y:q4 D)*(w.y:q4 D)*q231 D k hk
  map_zero':=by
    apply Subtype.ext
    change ((0:q3 k).x:q4 D)+((0:q3 k).y:q4 D)*q21 D=0
    simp
  map_add' z w:=by
    apply Subtype.ext
    change ((z+w).x:q4 D)+((z+w).y:q4 D)*q21 D =
      ((z.x:q4 D)+(z.y:q4 D)*q21 D) +
      ((w.x:q4 D)+(w.y:q4 D)*q21 D)
    simp only [q3.add_x,q3.add_y]
    push_cast
    ring
theorem q378 (α : q4 D) :
    ∃ r s : ℚ,α = algebraMap ℚ (q4 D) r+algebraMap ℚ (q4 D) s*q32 D:=by
  let P : ℚ[X]:=X^2+C (D : ℚ)
  have hPm:P.Monic:=Polynomial.monic_X_pow_add_C (D : ℚ) (by norm_num)
  have hPdeg:P.degree=2:=by
    have h1:(X^2 : ℚ[X]).degree=2:=Polynomial.degree_X_pow 2
    have h2:(C (D : ℚ) : ℚ[X]).degree< (X^2 : ℚ[X]).degree:=by
      rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt h2,h1]
  induction α using AdjoinRoot.induction_on with
  | ih p =>
    let q : ℚ[X]:=p %ₘ P
    have hqlt:q.degree< 2:=by
      rw [← hPdeg]
      exact Polynomial.degree_modByMonic_lt p hPm
    have hqeq:q=C (q.coeff 0)+C (q.coeff 1)*X:=by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have hci:q.coeff (i+2)=0:=by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          exact lt_of_lt_of_le hqlt (by norm_cast; omega)
        rw [hci]
        simp
    have hmk:AdjoinRoot.mk P p=AdjoinRoot.mk P q:=by
      have hdiv:=Polynomial.modByMonic_add_div p P
      have h1:=congrArg (AdjoinRoot.mk P) hdiv
      rw [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] at h1
      exact h1.symm
    refine ⟨q.coeff 0,q.coeff 1,?_⟩
    change AdjoinRoot.mk P p=AdjoinRoot.of P (q.coeff 0)+AdjoinRoot.of P (q.coeff 1)*AdjoinRoot.root P
    rw [hmk]
    conv_lhs=>rw [hqeq]
    rw [map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
theorem q395 (hD:0< D) {r s : ℚ}
    (h:algebraMap ℚ (q4 D) r+algebraMap ℚ (q4 D) s*q32 D=0) :
    r=0∧s=0:=by
  have hs:s=0:=by
    by_contra hs0
    have hδ : q32 D=algebraMap ℚ (q4 D) (-r/s):=by
      have hsK:algebraMap ℚ (q4 D) s≠0:=by
        intro h0
        exact hs0 ((algebraMap ℚ (q4 D)).injective (by rwa [map_zero]))
      have h1:algebraMap ℚ (q4 D) s*q32 D=algebraMap ℚ (q4 D) (-r):=by
        rw [map_neg]
        linear_combination h
      have h2:algebraMap ℚ (q4 D) s*algebraMap ℚ (q4 D) (-r/s) =
          algebraMap ℚ (q4 D) (-r):=by
        rw [← map_mul,mul_div_cancel₀ (-r) hs0]
      exact mul_left_cancel₀ hsK (h1.trans h2.symm)
    have hsqK:algebraMap ℚ (q4 D) ((-r/s)^2)=algebraMap ℚ (q4 D) (-(D : ℚ)):=by
      simp only [map_pow,← hδ,q110 D,map_neg,map_natCast]
    have hsqQ:(-r/s)^2 = -(D : ℚ):=(algebraMap ℚ (q4 D)).injective hsqK
    have hDpos:(0 : ℚ)< (D : ℚ):=Nat.cast_pos.mpr hD
    nlinarith [sq_nonneg (-r/s),hsqQ,hDpos]
  subst hs
  simp only [map_zero,zero_mul,add_zero] at h
  have hr:r=0:=(algebraMap ℚ (q4 D)).injective (by rwa [map_zero])
  exact ⟨hr,rfl⟩
noncomputable def q45:q4 D →+* q4 D :=
  AdjoinRoot.lift (algebraMap ℚ (q4 D)) (-q32 D) (by
    simp only [eval₂_add,eval₂_pow,eval₂_X,eval₂_C,neg_sq,q110]
    simp [map_natCast])
theorem q202 (r : ℚ) :
    q45 D (algebraMap ℚ (q4 D) r)=algebraMap ℚ (q4 D) r :=
  AdjoinRoot.lift_of _
theorem q396:q45 D (q32 D) = -q32 D :=
  AdjoinRoot.lift_root _
theorem q370 {x:q4 D} (hx:IsIntegral ℤ x) :
    IsIntegral ℤ (q45 D x):=by
  obtain ⟨p,hp,hev⟩ := hx
  refine ⟨p,hp,?_⟩
  have h1:=congrArg (q45 D) hev
  rw [map_zero,Polynomial.hom_eval₂] at h1
  have hcomp:(q45 D).comp (algebraMap ℤ (q4 D))=algebraMap ℤ (q4 D) :=
    RingHom.ext_int _ _
  rwa [hcomp] at h1
theorem q192 {q : ℚ} (hq:IsIntegral ℤ (algebraMap ℚ (q4 D) q)) :
    ∃ z : ℤ,(z : ℚ)=q:=by
  obtain ⟨p,hp,hev⟩ := hq
  have hqint:IsIntegral ℤ q:=by
    refine ⟨p,hp,?_⟩
    apply (algebraMap ℚ (q4 D)).injective
    rw [map_zero,Polynomial.hom_eval₂]
    have hcomp:(algebraMap ℚ (q4 D)).comp (algebraMap ℤ ℚ)=algebraMap ℤ (q4 D) :=
      RingHom.ext_int _ _
    rwa [hcomp]
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hqint
  exact ⟨z,hz⟩
end Aux
noncomputable def q331 (D : ℕ) (hsq:Squarefree D) (h3:D%4=3)
    [Fact (Irreducible (X^2+C (D : ℚ)))] :
    q3 (((D+1)/4 : ℕ) : ℤ) ≃+* 𝓞 (AdjoinRoot (X^2+C (D : ℚ))):=by
  have hD:0< D:=by omega
  let k : ℤ := (((D+1)/4 : ℕ) : ℤ)
  have hk:4*k=(D : ℤ)+1:=by omega
  refine RingEquiv.ofBijective (q463 D k hk) ⟨?_,?_⟩
  ·
    intro z w hzw
    have hval:=congrArg Subtype.val hzw
    change (z.x:q4 D)+(z.y:q4 D)*q21 D =
      (w.x:q4 D)+(w.y:q4 D)*q21 D at hval
    have h2:algebraMap ℚ (q4 D) (2*(z.x-w.x : ℚ)+(z.y-w.y : ℚ)) +
        algebraMap ℚ (q4 D) (z.y-w.y : ℚ)*q32 D=0:=by
      have hω := q141 D
      have hmul:(2:q4 D)*(((z.x:q4 D)+(z.y:q4 D)*q21 D) -
          ((w.x:q4 D)+(w.y:q4 D)*q21 D))=0:=by
        rw [hval,sub_self,mul_zero]
      simp only [map_add,map_sub,map_mul,map_intCast,map_ofNat]
      linear_combination hmul-((z.y:q4 D)-(w.y:q4 D))*hω
    obtain ⟨h1,h2'⟩ := q395 D hD h2
    have hy:z.y=w.y:=by exact_mod_cast sub_eq_zero.mp h2'
    have hx:z.x=w.x:=by
      have:(z.x : ℚ)=(w.x : ℚ):=by linarith [h1,h2']
      exact_mod_cast this
    apply q3.ext<;>assumption
  ·
    rintro ⟨α,hα⟩
    obtain ⟨r,s,hrseq⟩ := q378 D α
    have hσα : IsIntegral ℤ (q45 D α):=q370 D hα
    have hσα_eq:q45 D α = algebraMap ℚ (q4 D) r-algebraMap ℚ (q4 D) s*q32 D:=by
      rw [hrseq,map_add,map_mul,q202,q202,q396]
      ring
    have htr_int:IsIntegral ℤ (algebraMap ℚ (q4 D) (2*r)):=by
      have hsum : α + q45 D α = algebraMap ℚ (q4 D) (2*r):=by
        rw [hσα_eq,hrseq,map_mul,map_ofNat]
        ring
      rw [← hsum]
      exact hα.add hσα
    have hnm_int:IsIntegral ℤ (algebraMap ℚ (q4 D) (r^2+(D : ℚ)*s^2)):=by
      have hprod : α * q45 D α = algebraMap ℚ (q4 D) (r^2+(D : ℚ)*s^2):=by
        rw [hσα_eq,hrseq]
        simp only [map_add,map_mul,map_pow,map_natCast]
        linear_combination -(algebraMap ℚ (q4 D) s)^2*q110 D
      rw [← hprod]
      exact hα.mul hσα
    obtain ⟨t,ht⟩ := q192 D htr_int
    obtain ⟨n,hn⟩ := q192 D hnm_int
    let q : ℚ := 2*s
    have hDq2:(D : ℚ)*q^2=4*(n : ℚ)-(t : ℚ)^2:=by
      rw [ht,hn]
      change (D : ℚ)*(2*s)^2=4*(r^2+(D : ℚ)*s^2)-(2*r)^2
      ring
    have hqden_eq:(q.den : ℤ)^2*(4*n-t^2)=(D : ℤ)*q.num^2:=by
      have hden0:(q.den : ℚ)≠0:=Nat.cast_ne_zero.mpr q.den_nz
      have hqrat:(q.num : ℚ)=q*(q.den : ℚ):=(div_eq_iff hden0).mp (Rat.num_div_den q)
      have hQ:((q.den : ℤ)^2*(4*n-t^2) : ℚ)=((D : ℤ)*q.num^2 : ℚ):=by
        push_cast
        rw [← hDq2,hqrat]
        ring
      exact_mod_cast hQ
    have hden_sq_dvd:q.den*q.den∣D:=by
      have h1:(q.den : ℤ)^2∣(D : ℤ)*q.num^2:=⟨4*n-t^2,hqden_eq.symm⟩
      have h2:q.den*q.den∣D*q.num.natAbs^2:=by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs]
        simpa [sq] using h1
      have hcop:Nat.Coprime (q.den*q.den) (q.num.natAbs^2):=by
        have hc:=q.reduced.symm
        simpa [sq] using hc.pow 2 2
      exact hcop.dvd_of_dvd_mul_right h2
    have hden1:q.den=1:=Nat.isUnit_iff.mp (hsq q.den hden_sq_dvd)
    let u : ℤ := q.num
    have hu:(u : ℚ)=2*s:=by
      have hnd:=Rat.num_div_den q
      rw [hden1] at hnd
      simpa [u,q] using hnd
    have h4n:t^2+(D : ℤ)*u^2=4*n:=by
      have hQ:((t^2+(D : ℤ)*u^2 : ℤ) : ℚ)=((4*n : ℤ) : ℚ):=by
        push_cast
        rw [ht,hu,hn]
        ring
      exact_mod_cast hQ
    have hpar:(t-u)%2=0:=by
      have ht2:t%2=0∨t%2=1:=Int.emod_two_eq_zero_or_one t
      have hu2:u%2=0∨u%2=1:=Int.emod_two_eq_zero_or_one u
      rcases ht2 with ht0 | ht1<;>rcases hu2 with hu0 | hu1
      · omega
      · exfalso
        obtain ⟨a,ha⟩ : ∃ a,t=2*a:=⟨t/2,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,u=2*b+1:=⟨u/2,by omega⟩
        rw [ha,hb] at h4n
        have hdiv4:(4 : ℤ)∣(D : ℤ) :=
          ⟨n-a^2-(D : ℤ)*(b^2+b),by linarith⟩
        have hmod0:(D : ℤ)%4=0:=Int.emod_eq_zero_of_dvd hdiv4
        omega
      · exfalso
        obtain ⟨a,ha⟩ : ∃ a,t=2*a+1:=⟨t/2,by omega⟩
        obtain ⟨b,hb⟩ : ∃ b,u=2*b:=⟨u/2,by omega⟩
        rw [ha,hb] at h4n
        have hdiv4:(4 : ℤ)∣(1 : ℤ) :=
          ⟨n-a^2-a-(D : ℤ)*b^2,by linarith⟩
        have hmod0:(1 : ℤ)%4=0:=Int.emod_eq_zero_of_dvd hdiv4
        omega
      · omega
    let x : ℤ := (t-u)/2
    have h2x:2*x=t-u:=by omega
    refine ⟨⟨x,u⟩,?_⟩
    apply Subtype.ext
    change (x:q4 D)+(u:q4 D)*q21 D = α
    have h2eq:(2:q4 D)*((x:q4 D)+(u:q4 D)*q21 D) =
        (2:q4 D) * α := by
      have hω := q141 D
      have htrK:(t:q4 D)=algebraMap ℚ (q4 D) (2*r):=by
        rw [← ht]; simp
      have huK:(u:q4 D)=algebraMap ℚ (q4 D) (2*s):=by
        rw [← hu]; simp
      have h2xK:(2:q4 D)*(x:q4 D)=(t:q4 D)-(u:q4 D):=by
        exact_mod_cast h2x
      rw [hrseq]
      simp only [map_mul,map_ofNat] at htrK huK
      linear_combination h2xK+(u:q4 D)*hω + htrK+huK*q32 D
    exact mul_left_cancel₀ (by norm_num:(2:q4 D)≠0) h2eq
section Glue
open Polynomial
open scoped NumberField
theorem q326 {R S:Type*} [CommRing R] [CommRing S] [IsDedekindRing R]
    (e:R ≃+* S):IsDedekindRing S:=by
  have:IsNoetherianRing S:=isNoetherianRing_of_ringEquiv R e
  have:Ring.DimensionLEOne S:=Ring.DimensionLEOne.of_ringEquiv e.symm
  have:IsIntegrallyClosed S:=IsIntegrallyClosed.of_equiv e
  refine (isDedekindRing_iff S (FractionRing S)).mpr
    ⟨inferInstance,inferInstance,fun {x} hx =>
      (IsIntegrallyClosed.isIntegral_iff (R:=S) (K:=FractionRing S)).mp hx⟩
theorem q316 {R S:Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    (e:R ≃+* S):IsDedekindDomain S:=by
  have:IsDedekindRing S:=q326 e
  have:IsDomain S:=MulEquiv.isDomain R e.symm.toMulEquiv
  exact inferInstance
theorem q347 {K:Type*} [Field K] [NumberField K] (D : ℕ) (k : ℤ)
    [IsDomain (q3 k)] (e1:q3 k ≃+* 𝓞 K)
    (e2:ClassGroup (q3 k) ≃ Quot (@q20.proper D))
    (e3:Quot (@q20.proper D) ≃
      {f : ℤ × ℤ × ℤ // q40.IsReducedForm D f.1 f.2.1 f.2.2}) :
    NumberField.classNumber K={⟨a,b,c⟩ : ℤ × ℤ × ℤ | q40.IsReducedForm D a b c}.ncard:=by
  have h1:NumberField.classNumber K=Nat.card (ClassGroup (q3 k)):=by
    rw [NumberField.classNumber,← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (ClassGroup.mulEquiv e1).toEquiv).symm
  rw [h1,Nat.card_congr e2,Nat.card_congr e3,← Nat.card_coe_set_eq]
  rfl
end Glue
end q34
theorem q379 (D : ℕ) (hsq:Squarefree D) (h3:D%4=3) :
    letI:Fact (Irreducible (Polynomial.X^2+Polynomial.C (D:ℚ))) :=
      ⟨OMA.q37.quad_irred (by omega)⟩
    NumberField.classNumber (AdjoinRoot (Polynomial.X^2+Polynomial.C (D:ℚ))) =
      {v:ℤ×ℤ×ℤ | q40.IsReducedForm D v.1 v.2.1 v.2.2}.ncard:=by
  have hD:0< D:=by omega
  let _ :Fact (Irreducible (Polynomial.X^2+Polynomial.C (D : ℚ))) :=
    ⟨OMA.q37.quad_irred hD⟩
  let k : ℤ := (((D+1)/4 : ℕ) : ℤ)
  have hk:4*k-1=(D : ℤ):=by omega
  let e1:=q34.q331 D hsq h3
  have:IsDedekindDomain (q34.q3 k) :=
    q34.q316 e1.symm
  obtain ⟨e2⟩ := q34.q283
    D hsq h3 k hk
    (fun _ _ _ hd=>q34.q20.q394 hsq hd)
    (fun I hI=>q34.q404 hk hD I hI)
    (q34.q10 h3 hk)
    (q34.q102 h3 hk)
    (q34.q374 h3 hk)
    (fun _ _ hfg=>q34.q345 h3 hk hfg)
  obtain ⟨e3⟩ := q34.q20.q388 D hD
  exact q34.q347 D k e1 e2 e3
private theorem q248:OMA.q37.H4:=by
  classical
  intro s hs hsq hm
  letI:Fact (Irreducible (Polynomial.X^2+Polynomial.C (s:ℚ))) :=
    ⟨OMA.q37.quad_irred hs⟩
  have hf:=q379 s hsq (by omega)
  dsimp only at hf ⊢
  rw [hf]
  apply Set.ncard_le_ncard
  · rintro ⟨a,b,c⟩ hr
    have pp:=q34.q20.q224 hs hr
    obtain ⟨eq,ba,ac,_⟩ := hr
    refine ⟨?_,ba,ac,?_⟩
    · exact pp
    · change 4*a*c=(s:ℤ)+b^2
      change b^2-4*a*c=-(s:ℤ) at eq
      linarith
  · apply (Set.finite_Icc ((-(s:ℤ),-(s:ℤ),-(s:ℤ)):ℤ×ℤ×ℤ) ((s:ℤ),(s:ℤ),(s:ℤ))).subset
    rintro ⟨a,b,c⟩ ⟨ap,ba,ac,eq⟩
    change 0<a at ap
    change |b|≤a at ba
    change a≤c at ac
    change 4*a*c=(s:ℤ)+b^2 at eq
    have bb:b^2≤a^2:=by nlinarith [mul_self_le_mul_self (abs_nonneg b) ba,sq_abs b]
    have A:a^2≤a*c:=by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr ac)]
    have cS:c≤(s:ℤ):=by nlinarith [mul_nonneg (show 0≤a-1 by omega) (by omega:0≤c)]
    rw [abs_le] at ba
    change ((-(s:ℤ)≤a) ∧ -(s:ℤ)≤b ∧ -(s:ℤ)≤c)∧a≤(s:ℤ)∧b≤(s:ℤ)∧c≤(s:ℤ)
    omega
end
theorem OMA.reusedParent : type_of% @Erdos338.erdos_338.variants.triangular :=
  OMA.q92.main
    (OMA.q64.main
      (OMA.q63.main
        (OMA.q48.main
          (OMA.q77.main
            q243
            (OMA.q37.main
              q244 q246 q247 q248))
          q239 q238 q237)
        q242)
      q241)
    q428

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_triangular_R1.H1 := by
  -- The parent proof derives R1.H1 through its sub-reduction chain; that chain, reused verbatim.
  exact OMA.q64.main
    (OMA.q63.main
      (OMA.q48.main
        (OMA.q77.main
          q243
          (OMA.q37.main
            q244 q246 q247 q248))
        q239 q238 q237)
      q242)
    q241
