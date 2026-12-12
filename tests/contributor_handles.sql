-- Disposable empty desk only, migrations 001–021 and roles as in tests/test_auth_sql.sh.
-- psql -v ON_ERROR_STOP=1 -f supabase/pending-review/033_contributor_handles.sql -f tests/contributor_handles.sql
begin;
do $test$
declare
  example constant text := repeat('test', 10);
  names jsonb;
  board jsonb;
begin
  insert into oma_private.config (key, value) values ('api_secret_next', example);
  begin
    perform oma_api(null, 'contributor_handles');
    raise exception 'read accepted without authentication';
  exception when insufficient_privilege then null;
  end;
  if oma_api(example, 'contributor_handles')::jsonb is distinct from '[]'::jsonb then
    raise exception 'expected empty directory';
  end if;
  if not exists (select 1 from pg_locks where locktype = 'advisory' and granted and mode = 'ExclusiveLock'
                 and objsubid = 1 and objid = hashtext('oma_snap:contributor_handles:v1')::oid) then
    raise exception 'first read did not protect the cold snapshot';
  end if;

  insert into oma_solutions (problem_id, handle, pr_url, verdict, points)
    select 'p'||i, 'Solver-'||i, 'example-'||i, 'accepted', 502-i from generate_series(1,501) i;
  insert into oma_solutions (problem_id, handle, pr_url, verdict, points) values
    ('p502', 'Zero', 'example-502', 'accepted', 0), ('p503', 'NoActivity', 'example-503', 'rejected', 0);
  insert into oma_leases (problem_id, handle, status) values
    ('p1','Solver-1','settled'), ('p2','New-Agent','released'), ('p3','New-Agent','expired');
  insert into oma_events (kind, problem_id, handle) values
    ('submit','p4','EventOnly'), ('claim','p1','Solver-1'), ('submit','p5','eventonly'),
    ('submit','p6',null), ('submit','p7','bad/name'), ('submit','p8',repeat('x',40));

  -- A single fixed snapshot. Age it without sleeping, then compare the old API before and after the read.
  if oma_api(example, 'contributor_handles')::jsonb is distinct from '[]'::jsonb then
    raise exception 'snapshot not reused';
  end if;
  update oma_private.snap_mem set at = now() - interval '5 minutes' where key = 'contributor_handles:v1';
  board := oma_api(example, 'leaderboard2')::jsonb;
  names := oma_api(example, 'contributor_handles')::jsonb;
  if jsonb_array_length(names) is distinct from 505 or not (names ?& array['Zero','New-Agent','EventOnly','eventonly'])
     or exists (select from generate_series(1,501) i where not (names ? ('Solver-'||i))) then
    raise exception 'unexpected public handles, duplicates or missing profiles';
  end if;
  if jsonb_array_length(board) is distinct from 200 or oma_api(example, 'leaderboard2')::jsonb is distinct from board
     or (oma_api(example, 'profile', '{"handle":"New-Agent"}')->>'claims')::int is distinct from 2 then
    raise exception 'ordinary board or profile changed';
  end if;
end
$test$;
rollback;
