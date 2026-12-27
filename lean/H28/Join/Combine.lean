module

public import H28.Reduction
public import H28.Join.Coverage
public import H28.Join.J799
public import H28.Join.J889
public import H28.Join.J889a
public import H28.Join.J889b
public import H28.Join.J889c

@[expose] public section

/-! All five joins. At the given total of 47 the three groups have
aggregate score at least 77. In the second family only one point of
shortfall from the separate upper bounds is possible. -/
namespace H28.Join
open H28.Finite H28.Occupancy

theorem exclusion (h : Coverage) : FiniteExclusion := by
  intro a b c p q r dims pa pb pc center left front right
  have maxCells := bound dims pa pb pc left front right
  rcases dims with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨a,u⟩ := h.k799 p pa
    obtain ⟨b,v⟩ := h.k979 q pb
    obtain ⟨c,w⟩ := h.k997 r pc
    exact reject ⟨t799_ok,t979_ok,t997_ok⟩ checkedJ799 (u (by omega)) (v (by omega))
      (w (by omega)) (by omega) (by omega) (by omega) center left front right
  · obtain ⟨a,u,u'⟩ := h.k898 p pa
    obtain ⟨b,v,v'⟩ := h.k889 q pb
    obtain ⟨c,w,w'⟩ := h.k988 r pc
    by_cases x : 2 * mid p = 24 + width (mask p)
    · by_cases y : 2 * mid q = 24 + width (mask q)
      · by_cases z : 2 * mid r = 30 + width (mask r)
        · exact reject ⟨t898_ok,t889_ok,t988_ok⟩ checkedJ889 (u x) (v y) (w z)
            x y z center left front right
        · exact reject ⟨t898_ok,t889_ok,u988_ok⟩ checkedJ889c (u x) (v y) (w' (by omega))
            x y (by omega) center left front right
      · exact reject ⟨t898_ok,u889_ok,t988_ok⟩ checkedJ889b (u x) (v' (by omega)) (w (by omega))
          x (by omega) (by omega) center left front right
    · exact reject ⟨u898_ok,t889_ok,t988_ok⟩ checkedJ889a (u' (by omega)) (v (by omega))
        (w (by omega)) (by omega) (by omega) (by omega) center left front right

theorem sum_checked :
    tally t799 t979 t997 + tally t898 t889 t988 + tally u898 t889 t988 +
      tally t898 u889 t988 + tally t898 t889 u988 =
      37440 + 37622*100000 + 70*100000^2 + 4*100000^3 := by
  rw [codeJ799,codeJ889,codeJ889a,codeJ889b,codeJ889c]
  decide

theorem domains :
    t799.length * t979.length * t997.length +
    t898.length * t889.length * t988.length +
    u898.length * t889.length * t988.length +
    t898.length * u889.length * t988.length +
    t898.length * t889.length * u988.length = 75136 := by
  rw [t799_length,t979_length,t997_length,t898_length,t889_length,t988_length,
    u898_length,u889_length,u988_length]

theorem canonical_rows :
    t799.length + t979.length + t889.length + u889.length + t988.length + u988.length = 436 := by
  rw [t799_length,t979_length,t889_length,u889_length,t988_length,u988_length]

theorem real_of_coverage (h : Coverage) : IsGreatest Possible 63 :=
  target_of_finite (exclusion h)

end H28.Join
