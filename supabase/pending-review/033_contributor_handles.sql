-- Owner review required. Add one read to the existing secret-gated dispatcher.
-- The desk side of /a/[handle] activity (oma_profile and lib/handle.ts): a claim,
-- an accepted solution or an event. Keep the profile spelling, including case.
-- Only names go to the Worker. No search terms, per-query cache keys or new grants.
-- Rollback after reverting the reader: remove just the inserted WHEN branch
-- from the current oma_api definition. The unused snapshot can expire in place.
do $migration$
declare
  d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  anchor constant text := $a$    when 'profile' then
      return oma_profile(a->>'handle');$a$;
  branch constant text := $b$    when 'contributor_handles' then
      -- 018 serializes refreshes only if there is an old value to serve. On a
      -- cold miss use its lock too. A competing reader gets unavailable, not [].
      if not exists (select 1 from oma_private.snap_mem where key = 'contributor_handles:v1')
         and not pg_try_advisory_xact_lock(hashtext('oma_snap:contributor_handles:v1')) then
        return null;
      end if;
      return oma_private.cached('contributor_handles:v1', interval '5 minutes', $query$
        select coalesce(json_agg(handle order by handle collate "C")
          filter (where handle collate "C" ~ '^[A-Za-z0-9][A-Za-z0-9-]{0,38}$'), '[]'::json)
        from (
          select handle from public.oma_leases
          union
          select handle from public.oma_solutions where verdict = 'accepted'
          union
          select handle from public.oma_events where handle is not null
        ) people
      $query$);
$b$;
begin
  if to_regprocedure('oma_private.cached(text,interval,text)') is null or to_regclass('oma_private.snap_mem') is null then
    raise exception 'contributor_handles requires the desk snapshot cache';
  end if;
  if position(branch in d) > 0 then return; end if;
  if position('''contributor_handles''' in d) > 0 or array_length(string_to_array(d, anchor), 1) <> 2 then
    raise exception 'oma_api: unexpected contributor_handles or profile branch';
  end if;
  execute replace(d, anchor, branch || anchor);
end
$migration$;
