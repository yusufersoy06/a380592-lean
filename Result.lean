import Sound
import Standings
namespace Football

-- No search tree, memo table or feasibility interval in this statement.
def Exactly (n value : Nat) : Prop :=
  ∃ L : List Season, L.Nodup ∧ L.length = value ∧
      ∀ w : Season, w ∈ L ↔ w.length = n*(n-1) ∧ AllEqual n w

abbrev result11 : Nat := 16892685077134956432626821285067206614729
abbrev result12 : Nat := 22118931088839191026886066750466929317175259380715

theorem conclude (hc : both 10 = (result11+1,result12+1)) :
    Exactly 11 result11 ∧ Exactly 12 result12 := by
  obtain ⟨u,v⟩ := both_sound 10 result11 result12 hc
  exact ⟨⟨tiedSeasons 11, nodup_ties 11, (fromOutcomes 10).trans u, spec11⟩,
         ⟨tiedSeasons 12, nodup_ties 12, (fromOutcomes 11).trans v, spec12⟩⟩

#print axioms conclude
end Football
