import Outcomes
namespace Football
set_option maxHeartbeats 2000000
theorem games_formula (n : Nat) : numGames n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numGames,ih]
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]; omega

theorem nodup_ties (n : Nat) : (tiedSeasons n).Nodup :=
  (words_nodup _).sublist List.filter_sublist

-- Forward standings. This function does not take a target or a point bound.
def plus : Score → Score → Option Score
  | [], [] => some []
  | a::as', b::bs => (plus as' bs).map ((a+b)::·)
  | _, _ => none

def firstTeam : Nat → Season → Option (Int × Score × Season)
  | 0, w => some (0,[],w)
  | n+1, a::b::w => do
    let (r,vs,rest) ← firstTeam n w
    return ((pts a).1+(pts b).1+r, ((pts a).2+(pts b).2)::vs,rest)
  | _+1, _ => none

def standings : Nat → Season → Option Score
  | 0, [] => some []
  | 0, _::_ => none
  | n+1, w => do
    let (r,vs,rest) ← firstTeam n w
    let others ← standings n rest
    let totals ← plus vs others
    return r::totals

theorem row_equiv (xs : Score) (r : Int) (K : Score → Season → Bool) (w : Season) :
    playRow r xs K w = true ↔
      ∃ vs rest ys, firstTeam xs.length w = some (r,vs,rest) ∧
      plus vs ys = some xs ∧ K ys rest = true := by
  induction xs generalizing r K w with
  | nil =>
    simp only [playRow,List.length_nil,firstTeam,Option.some.injEq,Prod.mk.injEq]
    constructor
    · intro h
      split at h
      · exact ⟨[],w,[],⟨by omega,rfl,rfl⟩,rfl,h⟩
      · contradiction
    · rintro ⟨vs,rest,ys,⟨rfl,rfl,rfl⟩,e,h⟩
      cases ys <;> simp [plus] at e
      simpa using h
  | cons x xs ih =>
    match w with
    | [] => simp [playRow, firstTeam]
    | [_] => simp [playRow,firstTeam]
    | a::b::w =>
      rw [playRow,ih]
      simp only [List.length_cons,firstTeam]
      constructor
      · rintro ⟨vs,rest,ys,h,e,k⟩
        refine ⟨((pts a).2+(pts b).2)::vs,rest,(x-((pts a).2+(pts b).2))::ys,?_,?_,k⟩
        · simp [h]; omega
        · simp [plus,e];omega
      · rintro ⟨vs,rest,ys,h,e,k⟩
        cases t : firstTeam xs.length w with
        | none => simp [t] at h
        | some z =>
          obtain ⟨q,ds,rem⟩ := z
          simp [t] at h
          obtain ⟨h1,h2,h3⟩ := h
          subst vs; subst rest
          cases ys with
          | nil => simp [plus] at e
          | cons y ys =>
            cases g : plus ds ys with
            | none => simp [plus,g] at e
            | some zs =>
              simp [plus,g] at e
              refine ⟨ds,rem,ys,by simp;omega,by rw [g,e.2],?_⟩
              rw [show x-((pts a).2+(pts b).2) = y by omega]
              exact k

theorem plus_len {vs ys xs : Score} (h : plus vs ys = some xs) : ys.length = xs.length := by
  induction vs generalizing ys xs with
  | nil => cases ys <;> simp [plus] at h; simp [←h]
  | cons v vs ih =>
    cases ys with
    | nil => simp [plus] at h
    | cons y ys =>
      cases e : plus vs ys with
      | none => simp [plus,e] at h
      | some zs =>
        simp [plus,e] at h
        simp [←h,ih e]

theorem play_equiv (n : Nat) (xs : Score) (w : Season) (h : xs.length = n) :
    play n xs w = true ↔ standings n w = some xs := by
  induction n generalizing w xs with
  | zero =>
    simp at h; subst xs
    cases w <;> simp [play,standings]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp at h
      rw [play,row_equiv,h,standings]
      constructor
      · rintro ⟨vs,rest,ys,h1,h2,h3⟩
        have k := (ih ys rest ((plus_len h2).trans h)).mp h3
        simp [h1,k,h2]
      · intro a
        cases e : firstTeam n w with
        | none => simp [e] at a
        | some z =>
          obtain ⟨r,vs,rest⟩ := z
          cases g : standings n rest with
          | none => simp [e,g] at a
          | some ys =>
            cases k : plus vs ys with
            | none => simp [e,g,k] at a
            | some zs =>
              simp [e,g,k] at a
              obtain ⟨rfl,rfl⟩ := a
              exact ⟨vs,rest,ys,rfl,k,(ih ys rest ((plus_len k).trans h)).mpr g⟩

def AllEqual (n : Nat) (w : Season) : Prop :=
  ∃ p : Int, standings n w = some (List.replicate n p)

theorem spec11 (w : Season) :
    w ∈ tiedSeasons 11 ↔ w.length = 110 ∧ AllEqual 11 w := by
  rw [tied11_iff]
  simp only [AllEqual,hits,play_equiv _ _ _ (List.length_replicate ..)]

theorem spec12 (w : Season) :
    w ∈ tiedSeasons 12 ↔ w.length = 132 ∧ AllEqual 12 w := by
  rw [tied12_iff]
  simp only [AllEqual,hits,play_equiv _ _ _ (List.length_replicate ..)]

#print axioms spec12
#print axioms fromOutcomes
end Football
