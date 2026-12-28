import Scores
open Finset
open scoped Classical
noncomputable section
namespace League.Radix
set_option maxHeartbeats 2000000

theorem digit {X : Type} (S : Finset X) (e : X → ℕ) (b t : ℕ) (h : S.card < b) :
    ((∑ x ∈ S, b ^ e x) / b ^ t) % b = #{x ∈ S | e x = t} := by
  have hb : 0 < b := by omega
  let low := ∑ x ∈ S, if e x < t then b ^ e x else 0
  let high := ∑ x ∈ S, if t < e x then b ^ (e x - (t+1)) else 0
  let mid := #{x ∈ S | e x = t}
  have ml : mid < b := lt_of_le_of_lt (card_filter_le _ _) h
  have ll : low < b^t := by
    cases t with
    | zero => simp [low]
    | succ t =>
      calc
        low ≤ ∑ _x ∈ S, b^t := by
          apply sum_le_sum
          intro x _
          split
          · exact Nat.pow_le_pow_right hb (by omega)
          · omega
        _ < b^(t+1) := by
          rw [sum_const,smul_eq_mul,pow_succ,mul_comm S.card]
          exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  have dec : (∑ x ∈ S, b ^ e x) = low + b^t * (mid + high*b) := by
    have mc : mid = ∑ x ∈ S, if e x = t then 1 else 0 := by simp [mid]
    rw [mc]
    unfold low high
    rw [sum_mul, ← sum_add_distrib,mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy (e x) t with l|l|l
    · simp [l,l.ne,not_lt.mpr l.le]
    · simp [l]
    · simp only [not_lt.mpr l.le,l.ne',l,if_true,if_false,zero_add]
      rw [← pow_succ,← pow_add,show t+(e x-(t+1)+1)=e x by omega]
  rw [dec,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ll,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ml]

theorem uniqueDigits (q p : ℕ) (h : p < q) (k : ℕ) (x : Fin k → ℕ)
    (b : ∀ i, x i < p+q)
    (eq : (∑ i, x i*q^i.val) = ∑ i : Fin k, p*q^i.val) :
    ∀ i, x i = p := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at eq
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul] at eq
    have z := congrArg (fun a => a % q) eq
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h] at z
    have e : x 0 = p := by
      have t := b 0
      by_cases a : x 0 < q
      · rwa [Nat.mod_eq_of_lt a] at z
      rw [Nat.mod_eq_sub_mod (by omega : q ≤ x 0),Nat.mod_eq_of_lt (by omega : x 0 - q < q)] at z
      omega
    rw [e,add_right_inj] at eq
    exact Fin.cases e (ih (fun i => x i.succ) (fun i => b _) (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) eq))

variable {n : ℕ}
abbrev Board (n : ℕ) := Game (Fin n)
def legal (g : Board n) := ∀ i, g i i = 0
def boards (n : ℕ) : Finset (Board n) := {g : Board n | legal g}
def raw (g : Board n) (i : Fin n) := score g i - 2
def q (n : ℕ) := 4*(n-1)+1
def w (i : Fin n) := q n ^ i.val
def D (n : ℕ) := ∑ i : Fin n, w i
def E (g : Board n) := ∑ i, raw g i * w i
def B (n : ℕ) := 4^(n*(n-1))
def Z (n b : ℕ) := ∏ i : Fin n, ∏ j : Fin n, if i=j then 1 else
    b^(w i+w j) + b^(3*w i) + b^(3*w j)
def G (n b : ℕ) := ∑ j ∈ range n, b^(j*D n)
def target (n : ℕ) := 3*(n-1)*D n

def valAt (i j : Fin n) (c : C) := if i=j then 0 else home c
def oppAt (i j : Fin n) (c : C) := if i=j then 0 else away c
def factor (b : ℕ) (i j : Fin n) (c : C) :=
  (if i=j → c=0 then 1 else 0) *
  b^(valAt i j c * w i + oppAt i j c * w j)

theorem raw_sum (g : Board n) (l : legal g) (i : Fin n) :
    raw g i = ∑ j, (valAt i j (g i j) + oppAt j i (g j i)) := by
  have r (j : Fin n) : home (g i j) + away (g j i) =
      (valAt i j (g i j) + oppAt j i (g j i)) + if i=j then 2 else 0 := by
    by_cases h : i=j
    · subst j; simp [l i,home,away,valAt,oppAt]
    · simp [valAt,oppAt,h,Ne.symm h]
  simp [raw,score,r,sum_add_distrib]

theorem expand (n b : ℕ) : Z n b = ∑ g ∈ boards n, b ^ E g := by
  have f (i j : Fin n) : (if i=j then 1 else b^(w i+w j) + b^(3*w i) + b^(3*w j)) =
      ∑ c : C, factor b i j c := by
    by_cases e : i=j
    · subst j; simp [Fin.sum_univ_three,factor,valAt,oppAt]
    · simp [Fin.sum_univ_three,factor,valAt,oppAt,home,away,e]
  unfold Z boards
  rw [sum_filter]
  simp_rw [f,Fintype.prod_sum]
  apply sum_congr rfl
  intro g _
  have eq : (∀ i j, i = j → g i j = 0) ↔ legal g :=
    ⟨fun h i => h i i rfl, fun h i j e => by subst j; exact h i⟩
  simp only [factor,prod_mul_distrib,Fintype.prod_ite_zero,prod_const_one,eq]
  by_cases l : legal g
  · simp only [l,if_true,one_mul,prod_pow_eq_pow_sum,E,raw_sum g l,sum_add_distrib,
      add_mul,sum_mul]
    rw [sum_comm (f:=fun i j => oppAt i j (g i j)*w j)]
  · simp [l]

theorem size (n : ℕ) : (boards n).card = 3^(n*(n-1)) := by
  have e := expand n 1
  have h (i : Fin n) : (∏ j : Fin n, if i=j then (1:ℕ) else 3) = 3^(n-1) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [if_true,one_mul]
    trans ∏ _j ∈ (univ : Finset (Fin n)).erase i, (3:ℕ)
    · apply prod_congr rfl
      intro j hj
      exact if_neg (mem_erase.mp hj).1.symm
    · simp [card_erase_of_mem]
  simp only [Z,one_pow,show 1+1+1=3 by rfl,h,prod_const,card_univ,Fintype.card_fin,
    sum_const,smul_eq_mul,mul_one] at e
  rw [← e, ← pow_mul, Nat.mul_comm (n-1)]

theorem collision (g : Board n) (l : legal g) (p : ℕ)
    (lo : 2*(n-1) ≤ p) (hi : p ≤ 3*(n-1)) :
    E g = p * D n ↔ ∀ i, score g i = p+2 := by
  have h (i : Fin n) := scorebounds g l i
  simp only [Fintype.card_fin] at h
  unfold E D
  rw [Finset.mul_sum]
  constructor
  · intro e i
    have r := uniqueDigits (q n) p (by unfold q; omega) n (raw g)
      (fun j => by unfold raw q; have := h j; omega) e i
    unfold raw at r
    have := h i
    omega
  · intro t
    simp [raw,t]

def shifted (z : Board n × ℕ) := E z.1 + z.2 * D n
def goodPairs (n : ℕ) := ((boards n) ×ˢ range n).filter (fun z => shifted z = target n)

theorem good_iff (g : Board n) (j : ℕ) :
    (g,j) ∈ goodPairs n ↔ legal g ∧ j < n ∧ ∀ i, score g i = (3*(n-1)-j)+2 := by
  simp only [goodPairs,mem_filter,mem_product,boards,mem_univ,true_and,mem_range,
    shifted,target,and_assoc]
  refine and_congr_right fun l => and_congr_right fun hj => ?_
  rw [← collision g l _ (by omega) (by omega)]
  conv_lhs =>
    rhs
    rw [show 3*(n-1) = (3*(n-1)-j)+j by omega, add_mul]
  simp only [add_left_inj]

theorem totalPairs (hn : 0 < n) : (goodPairs n).card = a n := by
  rw [← total_eq (X:=Fin n) n (Fintype.card_fin n)]
  unfold total
  rw [Fintype.card_subtype]
  apply card_bij (fun z _ => z.1)
  · rintro ⟨g,j⟩ h
    obtain ⟨l,_,r⟩ := (good_iff g j).mp h
    exact mem_filter.mpr ⟨mem_univ _,l,_,r⟩
  · rintro ⟨g,j⟩ h ⟨f,k⟩ h' e
    change g=f at e
    subst f
    obtain ⟨_,a1,a2⟩ := (good_iff g j).mp h
    obtain ⟨_,b1,b2⟩ := (good_iff g k).mp h'
    have i := a2 ⟨0,hn⟩
    have t := b2 ⟨0,hn⟩
    rw [show j=k by omega]
  · intro g h
    obtain ⟨_,l,s,r⟩ := mem_filter.mp h
    have t := uniformBounds g l s r (by simpa)
    simp only [Fintype.card_fin] at t
    refine ⟨(g,3*n-1-s),(good_iff g _).mpr ⟨l,by omega,?_⟩,rfl⟩
    intro i
    rw [r]
    omega

def readDigit (n b : ℕ) := (Z n b * G n b / b ^ target n) % b

theorem read_large (hn : 0 < n) (b : ℕ) (hb : 3^(n*(n-1))*n < b) :
    readDigit n b = a n := by
  have e : Z n b * G n b = ∑ z ∈ (boards n) ×ˢ range n, b ^ shifted z := by
    rw [expand,sum_product,sum_mul]
    simp only [G,mul_sum,shifted,pow_add]
  unfold readDigit
  rw [e,digit _ _ _ _ (by rwa [card_product,size,card_range])]
  exact totalPairs hn

theorem capacity (hn : 3 ≤ n) : 3^(n*(n-1))*n < B n := by
  have t : ∀ k : ℕ, 3 ≤ k → 9^k*k < 16^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (9^k) (show 9*(k+1) ≤ 16*k by omega)]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ n*(n-1) by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))
  unfold B
  rw [hr,pow_add,pow_add,pow_mul,pow_mul,mul_right_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (t n hn) (by positivity : 0 < 3^r))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r))

theorem radix_formula (hn : 2 ≤ n) : readDigit n (B n) = a n := by
  by_cases e : n=2
  · subst n
    rw [← read_large (n:=2) (by decide) 32 (by decide)]
    simp only [readDigit,Z,G,D,target,w,q,B,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.prod_univ_zero,Fin.sum_univ_zero,Finset.sum_range_succ,Finset.range_zero,
      Finset.sum_empty]
    decide
  · exact read_large (by omega) _ (capacity (by omega))

theorem point_formula (hn : 2 ≤ n) (p : ℕ) (lo : 2*(n-1) ≤ p) (hi : p ≤ 3*(n-1)) :
    (Z n (B n) / B n ^ (p*D n)) % B n =
    #{g ∈ boards n | ∀ i, score g i = p+2} := by
  rw [expand,digit _ _ _ _ (by
    rw [size]; unfold B
    exact Nat.pow_lt_pow_left (by decide) (Nat.mul_ne_zero (by omega) (by omega)))]
  apply congrArg Finset.card
  apply filter_congr
  intro g hg
  exact collision g (mem_filter.mp hg).2 p lo hi

-- A specification involving only the desired scores, with no radix powers.
def targetOnly (n : ℕ) :=
  ∑ j ∈ range n, #{g ∈ boards n | ∀ i, score g i = (3*(n-1)-j)+2}

theorem target_count (hn : 0 < n) : targetOnly n = a n := by
  rw [← totalPairs hn]
  have card {X : Type} (S : Finset X) (P : X → Prop) [DecidablePred P] :
      (S.filter P).card = ∑ x ∈ S, if P x then 1 else 0 := by simp
  unfold targetOnly goodPairs
  simp_rw [card]
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro j hj
  have h : shifted (g,j) = target n ↔ ∀ i, score g i = (3*(n-1)-j)+2 := by
    have t := good_iff g j
    have l : legal g := (mem_filter.mp hg).2
    simpa only [goodPairs,mem_filter,mem_product,hg,hj,mem_range.mp hj,l,true_and] using t
  simp only [h]

theorem no_large_integers (hn : 2 ≤ n) :
    (Z n (B n) * G n (B n) / B n ^ target n) % B n = targetOnly n :=
  (radix_formula hn).trans (target_count (by omega)).symm

#print axioms radix_formula
#print axioms point_formula
#print axioms target_count
#print axioms no_large_integers
end League.Radix
