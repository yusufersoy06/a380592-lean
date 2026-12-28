import Proof
namespace Football
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

-- "win" is a win by the lower-indexed team, in either leg.
inductive Outcome where
  | win | draw | loss
  deriving DecidableEq, Repr
open Outcome
abbrev Season := List Outcome
def pts : Outcome → Int × Int
  | win => (3,0)
  | draw => (1,1)
  | loss => (0,3)

def words : Nat → List Season
  | 0 => [[]]
  | n+1 => (words n).map (win :: ·) ++ (words n).map (draw :: ·) ++
      (words n).map (loss :: ·)

theorem words_size (m : Nat) : (words m).length = 3^m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ]; omega

theorem words_exact (m : Nat) (w : Season) : w ∈ words m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons o w => cases o <;> simp [words,ih]

theorem words_nodup (m : Nat) : (words m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ n ih =>
    unfold List.Nodup at *
    simp [words,List.pairwise_append,List.pairwise_map,ih]
    rintro a _ b (⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> simp

-- Process both games against each successive opponent.
def playRow (r : Int) : Score → (Score → Season → Bool) → Season → Bool
  | [], K, w => if r = 0 then K [] w else false
  | x::xs, K, a::b::w =>
    playRow (r-((pts a).1+(pts b).1)) xs
      (fun ys => K ((x-((pts a).2+(pts b).2))::ys)) w
  | _::_, _, _ => false

def play : Nat → Score → Season → Bool
  | 0, xs, w => xs.isEmpty && w.isEmpty
  | _+1, [], w => w.isEmpty
  | n+1, r::xs, w => playRow r xs (play n) w

def numGames : Nat → Nat
  | 0 => 0
  | n+1 => numGames n + 2*n

def freq (m : Nat) (test : Season → Bool) := (words m).countP test

theorem stepOne (m : Nat) (test : Season → Bool) :
    freq (m+1) test = freq m (fun w => test (win::w)) +
      freq m (fun w => test (draw::w)) + freq m (fun w => test (loss::w)) := by
  simp only [freq,words,List.countP_append,List.countP_map]; rfl

theorem rowFreq (xs : Score) (r : Int) (K : Score → Season → Bool) (m : Nat) :
    freq (m+2*xs.length) (playRow r xs K) =
    row legs r xs (fun ys => freq m (K ys)) := by
  induction xs generalizing r K with
  | nil =>
    by_cases h : r = 0
    · simp [row,playRow,h]
    · simp [row,playRow,h,freq,List.countP_eq_zero]
  | cons x xs ih =>
    rw [show m+2*(x::xs).length = m+2*xs.length+1+1 by simp;omega]
    rw [stepOne,stepOne,stepOne,stepOne]
    simp only [playRow,pts,row,legs,match3]
    simp only [← ih]

theorem rowDepends (xs : Score) (r : Int) (F G : Cont)
    (e : ∀ l : Score, l.length = xs.length → F l = G l) :
    row legs r xs F = row legs r xs G := by
  induction xs generalizing F G r with
  | nil => simp [row,e [] rfl]
  | cons x xs ih =>
    rw [row,row]
    apply congrArg legs; funext a b
    apply ih; intro l hl
    exact e _ (by simp [hl])

theorem exactFreq (n : Nat) (xs : Score) (h : xs.length = n) :
    freq (numGames n) (play n xs) = count legs n xs := by
  induction n generalizing xs with
  | zero => simp at h; subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp at h
      rw [numGames,show numGames n + 2*n = numGames n + 2*xs.length by rw [h],
          show play (n+1) (x::xs) = playRow x xs (play n) by rfl,rowFreq,count]
      exact rowDepends xs x _ _ (fun ys hy => ih ys (hy.trans h))

-- For a fixed schedule the first team's total determines the only possible p.
theorem uniqueRow (xs ys : Score) (e : xs.length = ys.length)
    (r s : Int) (K L : Score → Season → Bool) (w : Season)
    (a : playRow r xs K w) (b : playRow s ys L w) : r = s := by
  induction xs generalizing r s ys K L w with
  | nil =>
    have ez : ys = [] := List.length_eq_zero_iff.mp e.symm; subst ys
    simp [playRow] at a b
    exact a.1.trans b.1.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      simp at e
      match w with
      | [] => simp [playRow] at a
      | [_] => simp [playRow] at a
      | i::j::w =>
        rw [playRow] at a b
        have := ih ys e _ _ _ _ _ a b
        omega

def hits (n : Nat) (p : Int) := play n (List.replicate n p)

theorem uniqueHit (n : Nat) (p q : Int) (w : Season)
    (a : hits (n+1) p w) (b : hits (n+1) q w) : p = q := by
  simp only [hits,List.replicate_succ,play] at a b
  exact uniqueRow _ _ (by simp) p q _ _ _ a b

def testPoint (n i : Nat) := hits n (2*((n:Int)-1)+i)
def tie (n : Nat) (w : Season) := (List.range n).any fun i => testPoint n i w

theorem disjointCount {α : Type} (l : List α) (A B : α → Bool)
    (h : ∀ a, A a → B a → False) :
    l.countP (fun x => A x || B x) = l.countP A + l.countP B := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have := h x
    simp only [List.countP_cons,ih]
    cases hx : A x <;> cases hy : B x <;> simp [hx,hy] at * <;> omega

theorem unionFreq (n : Nat) (l : List Nat) (hd : l.Nodup) :
    freq (numGames (n+1)) (fun w => l.any (fun i => testPoint (n+1) i w)) =
      (l.map (fun i => freq (numGames (n+1)) (testPoint (n+1) i))).sum := by
  induction l with
  | nil => simp [freq,List.countP_eq_zero]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons,List.sum_cons,←ih b,List.any_cons]
    apply disjointCount _ (testPoint (n+1) i) (fun w => l.any (fun j => testPoint (n+1) j w))
    intro w hi hw
    obtain ⟨j,hj,h⟩ := List.any_eq_true.mp hw
    have eq := uniqueHit n _ _ w hi h
    have : i = j := by omega
    exact a (this.symm ▸ hj)

def tiedSeasons (n : Nat) := (words (numGames n)).filter (tie n)

theorem fromOutcomes (n : Nat) : (tiedSeasons (n+1)).length = answer (n+1) := by
  unfold tiedSeasons
  rw [←List.countP_eq_length_filter]
  change freq _ _ = _
  unfold tie
  rw [unionFreq n _ List.nodup_range]
  unfold answer
  congr 1
  apply List.map_congr_left
  intro i _
  exact exactFreq _ _ (List.length_replicate ..)

theorem hit_nonzero (n : Nat) (p : Int) (w : Season)
    (len : w.length = numGames n) (hw : hits n p w) :
    count legs n (List.replicate n p) ≠ 0 := by
  rw [←exactFreq n _ (List.length_replicate ..)]
  intro e
  exact List.countP_eq_zero.mp e w ((words_exact _ _).mpr len) hw

theorem tied11_iff (w : Season) :
    w ∈ tiedSeasons 11 ↔ w.length = 110 ∧ ∃ p : Int, hits 11 p w := by
  simp only [tiedSeasons,List.mem_filter,words_exact,tie,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,i,_,q⟩; exact ⟨h,_,q⟩
  · rintro ⟨h,p,q⟩
    have b := common11 p (hit_nonzero 11 p w h q)
    refine ⟨h,(p-20).toNat,by omega,?_⟩
    unfold testPoint
    rw [show 2*(((11:Nat):Int)-1)+↑(p-20).toNat = p by omega]
    exact q

theorem tied12_iff (w : Season) :
    w ∈ tiedSeasons 12 ↔ w.length = 132 ∧ ∃ p : Int, hits 12 p w := by
  simp only [tiedSeasons,List.mem_filter,words_exact,tie,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,i,_,q⟩; exact ⟨h,_,q⟩
  · rintro ⟨h,p,q⟩
    have b := common12 p (hit_nonzero 12 p w h q)
    refine ⟨h,(p-22).toNat,by omega,?_⟩
    unfold testPoint
    rw [show 2*(((12:Nat):Int)-1)+↑(p-22).toNat = p by omega]
    exact q
end Football
